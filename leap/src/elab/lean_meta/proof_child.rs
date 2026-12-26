//! A large proof in a child process, forked at its statement. The child goes on exactly as the module would, from the
//! module's whole state, warm. Once the proof is elaborated, a short-lived process forked from it takes that state
//! apart, leaves what the proof added in a file that the owner has open, and ends. The child finishes and lints the
//! command, leaves its messages in another file, and ends too. A child that may not go on (it would write a cell the
//! module started with, reach outside the process, or need the module's kernel) leaves the reason instead, and the owner
//! runs the proof from the state it froze.
#![forbid(unsafe_code)]
use super::command_runtime::Observations;
use super::proof_worker::Output;
use crate::elab::log::RenderedLog;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

/// One result of a child: a file that is complete once the pipe ends, for every process that has both open.
pub(super) struct Part<T> {
    name: String,
    done: std::io::PipeReader,
    file: std::fs::File,
    response: Mutex<Option<Result<T, String>>>,
}

pub(in crate::elab) struct Receiver {
    pub(super) proof: Part<(Output, Observations)>,
    pub(super) log: Arc<Part<(RenderedLog, Observations)>>,
}

impl<T: serde::de::DeserializeOwned> Part<T> {
    pub(super) fn ready(&self) -> bool {
        self.response.lock().expect("one thread").is_some() || self.poll(0)
    }

    fn poll(&self, timeout: i32) -> bool { ended(self.done.as_raw_fd(), timeout) }

    /// Wait for the result, and read what `read` wants of it.
    pub(super) fn with<R>(&self, read: impl FnOnce(&mut Result<T, String>) -> R) -> R {
        let mut response = self.response.lock().expect("one thread");
        read(response.get_or_insert_with(|| {
            let began = Instant::now();
            if debug() && !self.poll(0) {
                let trace = std::backtrace::Backtrace::force_capture().to_string();
                let short = |l: &str| {
                    let (mut depth, mut name) = (0, String::new());
                    for c in l.trim().split_once(": ").map_or("", |x| x.1).chars() {
                        match c { '<' => depth += 1, '>' => depth -= 1, c if depth == 0 => name.push(c), _ => {} }
                    }
                    name.trim_matches(':').rsplit("::").next().unwrap_or("").to_owned()
                };
                let names: Vec<_> = trace.lines().filter(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit()))
                    .map(short).filter(|n| !n.is_empty() && !n.contains("closure") && !n.contains("call_once") && !n.contains("initialize") && !n.contains("get_or_init"))
                    .skip(2).take(24).collect();
                eprintln!("wait {}: {}", self.name, names.join(" < "));
            }
            while !self.poll(-1) {}
            let waited = began.elapsed().as_secs_f64();
            let r = self.read();
            WAITED.with_borrow_mut(|w| { w.0 += waited; w.1 += began.elapsed().as_secs_f64() - waited; });
            r
        }))
    }

    pub(super) fn take(&self) -> Result<T, String> {
        self.with(|r| std::mem::replace(r, Err("the result is taken".into())))
    }

    fn read(&self) -> Result<T, String> {
        let len = self.file.metadata().map_err(|e| e.to_string())?.len() as usize;
        if len == 0 { return Err(format!("the process of {} ended without a result", self.name)); }
        let mut bytes = vec![0; len];
        self.file.read_exact_at(&mut bytes, 0).map_err(|e| e.to_string())?;
        bincode::deserialize::<Result<T, String>>(&bytes).map_err(|e| e.to_string())?
    }
}

fn ended(fd: i32, timeout: i32) -> bool {
    let mut fds = [libc::pollfd { fd, events: libc::POLLIN, revents: 0 }];
    leap_sys::process::poll_fds(&mut fds, timeout).is_ok_and(|n| n != 0)
}

type End = (std::io::PipeWriter, std::fs::File);

/// A part's two ends.
fn part<T>(name: &str) -> Result<(Part<T>, End), String> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let failed = |e: std::io::Error| format!("a proof's file: {e}");
    let path = std::env::temp_dir().join(format!("leap-proof-{}-{}", std::process::id(), NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let file = std::fs::File::options().read(true).write(true).create_new(true).open(&path).map_err(failed)?;
    std::fs::remove_file(&path).map_err(failed)?;
    let (done, write) = std::io::pipe().map_err(failed)?;
    let own = file.try_clone().map_err(failed)?;
    Ok((Part { name: name.into(), done, file, response: Mutex::new(None) }, (write, own)))
}

struct Writer {
    name: String,
    proof: Option<End>,
    log: Option<End>,
    /// The process that writes the proof.
    sender: Option<OwnedFd>,
    began: Instant,
    cpu: f64,
}

thread_local! {
    /// In a child: where its packet goes.
    static WRITER: RefCell<Option<Writer>> = const { RefCell::new(None) };
    /// In an owner: the children that may still run.
    static RUNNING: RefCell<Vec<OwnedFd>> = const { RefCell::new(Vec::new()) };
    static FORKS: RefCell<(usize, usize, f64)> = const { RefCell::new((0, 0, 0.0)) };
    static WAITED: RefCell<(f64, f64)> = const { RefCell::new((0.0, 0.0)) };
}

pub(in crate::elab) enum Side { Child, Owner(Receiver) }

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

pub(in crate::elab) fn fork(name: String) -> Result<Side, String> {
    let ((proof, proof_end), (log, log_end)) = (part(&name)?, part(&name)?);
    let began = Instant::now();
    match crate::build::recovery::fork_child("a proof's process") {
        crate::build::recovery::Forked::Child => {
            crate::build::recovery::leave_lane();
            lean_rt::obj::after_fork();
            crate::elab::allocator_after_fork();
            RUNNING.with_borrow_mut(|r| r.clear());
            WRITER.set(Some(Writer { name, proof: Some(proof_end), log: Some(log_end), sender: None, began, cpu: thread_time() }));
            Ok(Side::Child)
        }
        crate::build::recovery::Forked::Parent(_, pid) => {
            RUNNING.with_borrow_mut(|r| r.push(pid));
            FORKS.with_borrow_mut(|f| { f.0 += 1; f.2 += began.elapsed().as_secs_f64(); });
            Ok(Side::Owner(Receiver { proof, log: Arc::new(log) }))
        }
    }
}

/// In a child whose proof is elaborated: fork the process that sends it. True in that process.
pub(super) fn fork_sender() -> bool {
    match crate::build::recovery::fork_child("a proof's sender") {
        crate::build::recovery::Forked::Child => {
            WRITER.with_borrow_mut(|w| drop(w.as_mut().expect("a child").log.take()));
            true
        }
        crate::build::recovery::Forked::Parent(_, pid) => {
            WRITER.with_borrow_mut(|w| {
                let w = w.as_mut().expect("a child");
                w.proof = None;
                w.sender = Some(pid);
            });
            false
        }
    }
}

fn write<T: serde::Serialize>((done, file): End, result: &Result<T, String>) -> usize {
    let bytes = bincode::serialize(result).unwrap_or_else(|e| bincode::serialize(&Err::<T, _>(e.to_string())).expect("a reason"));
    let wrote = file.write_all_at(&bytes, 0);
    drop(done);
    if wrote.is_err() { eprintln!("split child FAILED to write"); }
    bytes.len()
}

/// End the sender with the proof.
pub(super) fn send(result: Result<(Output, Observations), String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    let len = write(w.proof.take().expect("an unsent proof"), &result);
    let (wall, reason) = (w.began.elapsed().as_secs_f64(), result.err().map_or(String::new(), |r| format!(" DECLINED {r}")));
    eprintln!("split sent {}: after {wall:.3} s, {len} bytes{reason}", w.name);
    leap_sys::process::exit_now(0)
}

/// End the child with its command's messages.
pub(super) fn end(result: Result<(RenderedLog, Observations), String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    let reason = result.as_ref().err().map_or(String::new(), |r| format!(" DECLINED {r}"));
    if let Some(end) = w.proof.take() { write::<(Output, Observations)>(end, &Err(format!("the command ended before its proof{reason}"))); }
    let len = write(w.log.take().expect("an unsent log"), &result);
    let (wall, cpu) = (w.began.elapsed().as_secs_f64(), thread_time() - w.cpu);
    eprintln!("split child {}: {wall:.3} s, cpu {cpu:.3} s, {len} bytes, {}{reason}", w.name, usage());
    // The sender ends with this process.
    if let Some(sender) = w.sender { while !ended(sender.as_raw_fd(), -1) {} }
    leap_sys::process::exit_now(0)
}

/// What the module's children cost its owner.
pub(crate) fn report(module: &str) {
    if debug() { eprintln!("split pid {module} {}", std::process::id()); }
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

thread_local! { static COMMAND: std::cell::Cell<Option<(usize, f64)>> = const { std::cell::Cell::new(None) }; }

/// Record the time since the command before began, as `#LINE`, and begin the one at `line`.
pub(crate) fn record_command(module: &str, line: Option<usize>) {
    if !recording() { return; }
    let now = thread_time();
    if let Some((before, began)) = COMMAND.replace(line.map(|l| (l, now))) { record(module, &format!("#{before}"), now - began); }
}

pub(crate) fn debug() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LEAP_TEST_PROOF_DEBUG").is_some())
}
