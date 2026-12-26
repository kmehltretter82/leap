//! A large proof in a child process, forked at its statement. The child has the owner's whole state, warm. It
//! elaborates the proof, finishes and lints its command, leaves one packet in a file that both processes have open, and
//! ends. A child that may not go on (it would write a cell the module started with, reach outside the process, or need
//! the module's kernel) leaves the reason instead, and the owner runs the proof from the state it froze.
#![forbid(unsafe_code)]
use super::command_runtime::Observations;
use super::proof_worker::Output;
use crate::elab::log::RenderedLog;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Packet {
    pub(super) output: Output,
    pub(super) log: RenderedLog,
    pub(super) observed: Observations,
}

type Response = Result<Packet, String>;

/// The owner's end, which later children inherit: the pipe's end of file says that the packet is complete, to every
/// process that asks.
pub(super) struct Receiver {
    name: String,
    done: std::io::PipeReader,
    file: std::fs::File,
    response: Mutex<Option<Response>>,
}

impl Receiver {
    pub(super) fn ready(&self) -> bool {
        self.response.lock().expect("one thread").is_some() || self.poll(0)
    }

    fn poll(&self, timeout: i32) -> bool {
        let mut fds = [libc::pollfd { fd: self.done.as_raw_fd(), events: libc::POLLIN, revents: 0 }];
        leap_sys::process::poll_fds(&mut fds, timeout).is_ok_and(|n| n != 0)
    }

    /// Wait for the packet, and read what `read` wants of it.
    pub(super) fn with<T>(&self, read: impl FnOnce(&mut Response) -> T) -> T {
        let mut response = self.response.lock().expect("one thread");
        read(response.get_or_insert_with(|| {
            let began = Instant::now();
            while !self.poll(-1) {}
            let waited = began.elapsed().as_secs_f64();
            let r = self.read();
            WAITED.with_borrow_mut(|w| { w.0 += waited; w.1 += began.elapsed().as_secs_f64() - waited; });
            r
        }))
    }

    pub(super) fn take(&self) -> Response {
        self.with(|r| std::mem::replace(r, Err("the packet is taken".into())))
    }

    fn read(&self) -> Response {
        let len = self.file.metadata().map_err(|e| e.to_string())?.len() as usize;
        if len == 0 { return Err(format!("the process of {} ended without a result", self.name)); }
        let mut bytes = vec![0; len];
        self.file.read_exact_at(&mut bytes, 0).map_err(|e| e.to_string())?;
        bincode::deserialize::<Response>(&bytes).map_err(|e| e.to_string())?
    }
}

struct Writer { name: String, done: std::io::PipeWriter, file: std::fs::File, output: Option<Result<Vec<u8>, String>>, began: Instant, cpu: f64 }

thread_local! {
    /// In a child: where its packet goes.
    static WRITER: RefCell<Option<Writer>> = const { RefCell::new(None) };
    /// In an owner: the children that may still run.
    static RUNNING: RefCell<Vec<OwnedFd>> = const { RefCell::new(Vec::new()) };
    static FORKS: RefCell<(usize, usize, f64)> = const { RefCell::new((0, 0, 0.0)) };
    static WAITED: RefCell<(f64, f64)> = const { RefCell::new((0.0, 0.0)) };
}

pub(super) enum Side { Child, Owner(Receiver) }

pub(crate) fn in_child() -> bool { WRITER.with_borrow(|w| w.is_some()) }

/// The proofs to fork, by module: `LEAP_TEST_PROOF_CHILDREN` names a JSON file.
fn plan() -> &'static FxHashMap<String, FxHashSet<String>> {
    static PLAN: OnceLock<FxHashMap<String, FxHashSet<String>>> = OnceLock::new();
    PLAN.get_or_init(|| match std::env::var("LEAP_TEST_PROOF_CHILDREN") {
        Ok(path) => serde_json::from_slice(&std::fs::read(path).expect("the plan")).expect("a plan"),
        Err(_) => Default::default(),
    })
}

pub(crate) fn planned(module: &str) -> bool { !in_child() && plan().contains_key(module) }

/// Whether the proof of `name` gets a child now: it is planned, and fewer than `LEAP_TEST_PROOF_WIDTH` run.
pub(in crate::elab) fn admit(module: &str, name: &str) -> bool {
    if in_child() || !plan().get(module).is_some_and(|names| names.contains(name)) { return false; }
    static MOST: OnceLock<usize> = OnceLock::new();
    let most = *MOST.get_or_init(|| std::env::var("LEAP_TEST_PROOF_WIDTH").map_or(1, |n| n.parse().expect("a number")));
    let free = RUNNING.with_borrow_mut(|running| {
        running.retain(|pid| !crate::build::recovery::exited(pid));
        running.len() < most
    }) && !crate::build::recovery::other_threads();
    if !free { FORKS.with_borrow_mut(|f| f.1 += 1); }
    free
}

pub(super) fn fork(name: String) -> Result<Side, String> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!("leap-proof-{}-{}", std::process::id(), NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let file = std::fs::File::options().read(true).write(true).create_new(true).open(&path).map_err(|e| format!("a proof's file: {e}"))?;
    std::fs::remove_file(&path).map_err(|e| format!("a proof's file: {e}"))?;
    let (read, write) = std::io::pipe().map_err(|e| format!("a proof's pipe: {e}"))?;
    let began = Instant::now();
    match crate::build::recovery::fork_child("a proof's process") {
        crate::build::recovery::Forked::Child => {
            crate::build::recovery::leave_lane();
            lean_rt::obj::after_fork();
            crate::elab::allocator_after_fork();
            RUNNING.with_borrow_mut(|r| r.clear());
            WRITER.set(Some(Writer { name, done: write, file, output: None, began, cpu: thread_time() }));
            Ok(Side::Child)
        }
        crate::build::recovery::Forked::Parent(_, pid) => {
            RUNNING.with_borrow_mut(|r| r.push(pid));
            FORKS.with_borrow_mut(|f| { f.0 += 1; f.2 += began.elapsed().as_secs_f64(); });
            Ok(Side::Owner(Receiver { name, done: read, file, response: Mutex::new(None) }))
        }
    }
}

/// In a child: keep the proof's result, which its own command consumes next.
pub(super) fn keep(output: Result<Vec<u8>, String>) {
    WRITER.with_borrow_mut(|w| w.as_mut().expect("a child").output = Some(output));
}

/// Whether this child cannot succeed any more.
pub(super) fn declined() -> bool {
    WRITER.with_borrow(|w| w.as_ref().is_some_and(|w| matches!(w.output, Some(Err(_)))))
}

/// End the child with its command's messages, or the reason why there are none.
pub(crate) fn end(rest: Result<Vec<u8>, String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    let output = w.output.take().unwrap_or_else(|| Err("the command ended before its proof".into()));
    let (bytes, reason) = match output.and_then(|output| rest.map(|rest| (output, rest))) {
        // `Response` as bincode writes it: the variant, then the packet's fields.
        Ok((output, rest)) => ([&0u32.to_le_bytes()[..], &output, &rest].concat(), String::new()),
        Err(reason) => (bincode::serialize(&Response::Err(reason.clone())).expect("a reason"), format!(" DECLINED {reason}")),
    };
    let wrote = w.file.write_all_at(&bytes, 0);
    let (wall, cpu) = (w.began.elapsed().as_secs_f64(), thread_time() - w.cpu);
    drop(w.done);
    eprintln!("split child {}: {wall:.3} s, cpu {cpu:.3} s, {} bytes, {}{reason}{}", w.name, bytes.len(), usage(), if wrote.is_ok() { "" } else { " FAILED to write" });
    leap_sys::process::exit_now(0)
}

/// What the module's children cost its owner.
pub(crate) fn report(module: &str) {
    let ((forked, kept, time), (waited, read)) = (FORKS.take(), WAITED.take());
    if forked + kept > 0 {
        eprintln!("split {module}: cpu {:.3} s, {forked} forks in {time:.4} s, {kept} not, waited {waited:.3} s, read {read:.3} s, {}", thread_time(), usage());
    }
}

pub(crate) fn thread_time() -> f64 {
    let text = std::fs::read_to_string("/proc/thread-self/schedstat").unwrap_or_default();
    text.split(' ').next().and_then(|t| t.parse::<u64>().ok()).unwrap_or(0) as f64 / 1e9
}

/// This process's user and system time, minor faults and private written memory.
fn usage() -> String {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    let f: Vec<u64> = stat.rsplit(')').next().unwrap_or("").split_whitespace().map(|x| x.parse().unwrap_or(0)).collect();
    let at = |i: usize| f.get(i).copied().unwrap_or(0);
    let memory = std::fs::read_to_string("/proc/self/smaps_rollup").unwrap_or_default();
    let dirty = memory.lines().find_map(|l| l.strip_prefix("Private_Dirty:")).and_then(|l| l.trim().split(' ').next()?.parse::<u64>().ok()).unwrap_or(0);
    format!("user {:.2} s, system {:.2} s, {} faults, private {} MB", at(11) as f64 / 100.0, at(12) as f64 / 100.0, at(7), dirty / 1024)
}

pub(crate) fn recording() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LEAP_TEST_PROOF_RECORD").is_some())
}

pub(crate) fn record(module: &str, what: &str, seconds: f64) {
    use std::io::Write;
    static FILE: OnceLock<Option<std::fs::File>> = OnceLock::new();
    if let Some(mut f) = FILE.get_or_init(|| std::env::var_os("LEAP_TEST_PROOF_RECORD").and_then(|p| std::fs::File::options().create(true).append(true).open(p).ok())).as_ref() {
        let _ = f.write_all(format!("{module}\t{what}\t{seconds:.6}\n").as_bytes());
    }
}

/// JSON values within a packet: `bincode` needs a type that says how to read itself.
pub(super) mod json {
    use serde::{Deserialize, Serialize, de::DeserializeOwned};
    pub(in super::super) fn serialize<T: Serialize, S: serde::Serializer>(v: &T, s: S) -> Result<S::Ok, S::Error> {
        serde_json::to_vec(v).map_err(serde::ser::Error::custom)?.serialize(s)
    }
    pub(in super::super) fn deserialize<'de, T: DeserializeOwned, D: serde::Deserializer<'de>>(d: D) -> Result<T, D::Error> {
        serde_json::from_slice(&Vec::<u8>::deserialize(d)?).map_err(serde::de::Error::custom)
    }
}
