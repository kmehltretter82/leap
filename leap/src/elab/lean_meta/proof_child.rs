//! A large proof in a child process, forked at its statement. The child goes on exactly as the module would, from the
//! module's whole state, warm. Once the proof is elaborated, a short-lived process forked from it takes that state
//! apart, leaves what the proof added in a file that the owner has open, and ends. The child finishes and lints the
//! command, leaves its messages in another file, and ends too. A child that may not go on (it would write a cell the
//! module started with, reach outside the process, or need the module's kernel) leaves the reason instead, and the owner
//! runs the proof from the state it froze.
#![forbid(unsafe_code)]
use super::command_runtime::Observations;
use super::proof_worker::Output;
use crate::build::{proof_times::{Proof, ProofTimes}, recovery::{self, PoolSlot}};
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
    _slot: PoolSlot,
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

/// The most children that run at once for one module.
const CHILDREN: usize = 2;

/// The module this process builds.
struct Module {
    chosen: FxHashSet<String>,
    /// Every proof gets a child, room or not ([`every`]).
    every: bool,
    /// The proofs that children answered, those the owner ran again, and those only linted again.
    outcomes: [usize; 3],
    began: Instant,
    times: ProofTimes,
    /// Each proof's place in `times`.
    places: FxHashMap<String, usize>,
    /// The proofs that are not to have a child in the next build.
    stay: FxHashSet<String>,
}

/// The children of the module this process built last.
pub(crate) fn take_count() -> usize { COUNT.take() }

thread_local! { static COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
thread_local! { static MODULE: RefCell<Option<Module>> = const { RefCell::new(None) }; }

/// Whether a test wants every proof in a lane in a child: `LEAP_TEST_PROOF_CHILDREN=all`.
pub(crate) fn every() -> bool { std::env::var_os("LEAP_TEST_PROOF_CHILDREN").is_some_and(|v| v == "all") }

/// Begin `module`, whose last build left the times in `dir` that choose its children.
pub(crate) fn enter_module(dir: Option<&std::path::Path>, module: &str) {
    let most = std::env::var("LEAP_TEST_PROOF_WIDTH").map_or(CHILDREN, |n| n.parse().expect("a number"));
    let width = most.min(crate::build::recovery::module_width() - 1);
    let times = dir.and_then(|dir| ProofTimes::read(dir, module));
    let chosen = times.as_ref().map(|t| t.choose(width)).unwrap_or_default();
    if debug() { eprintln!("split plan {module}: width {width} of {}, times {:?}, chosen {}", recovery::module_width(), times.as_ref().map(|t| (t.whole, t.proofs.len())), chosen.len()); }
    let stay = times.into_iter().flat_map(|t| t.proofs).filter(|p| p.stays).map(|p| p.name).collect();
    MODULE.set(Some(Module { chosen, every: every(), outcomes: [0; 3], began: Instant::now(), times: ProofTimes::default(), places: FxHashMap::default(), stay }));
}

/// End the module, whose times are for the next build when it was built.
pub(crate) fn leave_module(dir: Option<&std::path::Path>, module: &str, built: bool) {
    let Some(mut m) = MODULE.take() else { return };
    let waited = report(module);
    if m.every { let [answered, again, linted] = m.outcomes; eprintln!("{module}: proof children: answered={answered} again={again} linted={linted}"); }
    let Some(dir) = dir.filter(|_| built) else { return };
    m.times.whole += m.began.elapsed().as_secs_f64() - waited;
    for p in &mut m.times.proofs { p.stays = m.stay.contains(&p.name); }
    m.times.write(dir, module);
}

/// The proof of `name` took `seconds` in this process.
pub(in crate::elab) fn note(name: &str, seconds: f64) {
    MODULE.with_borrow_mut(|m| if let Some(m) = m {
        let next = m.times.proofs.len();
        let place = *m.places.entry(name.to_owned()).or_insert(next);
        if place == next { m.times.proofs.push(Proof { name: name.to_owned(), seconds, stays: false }); } else { m.times.proofs[place].seconds = seconds; }
    });
}

/// The proof of `name` took `seconds` in its child.
pub(super) fn note_child(name: &str, seconds: f64) {
    note(name, seconds);
    MODULE.with_borrow_mut(|m| if let Some(m) = m { m.times.whole += seconds; m.outcomes[0] += 1; });
}

/// The owner runs the proof of `name` again after a child, for its result or only for its linters.
pub(super) fn note_again(name: &str, linters: bool) {
    MODULE.with_borrow_mut(|m| if let Some(m) = m {
        m.outcomes[1 + usize::from(linters)] += 1;
        m.stay.insert(name.to_owned());
    });
}

/// In a child: the time noted for its proof.
pub(super) fn sent_time() -> f64 {
    WRITER.with_borrow(|w| {
        let name = &w.as_ref().expect("a child").name;
        MODULE.with_borrow(|m| m.as_ref().and_then(|m| Some(m.times.proofs[*m.places.get(name)?].seconds))).unwrap_or(0.0)
    })
}

/// Whether proofs of this module may run in children.
pub(crate) fn planned() -> bool { !in_child() && MODULE.with_borrow(|m| m.as_ref().is_some_and(|m| m.every || !m.chosen.is_empty())) }

/// One of the machine's lane slots for the proof of `name`, when the proof is to run in a child and there is room.
pub(in crate::elab) fn admit(name: &str) -> Option<PoolSlot> {
    if in_child() { return None; }
    let (every, chosen) = MODULE.with_borrow(|m| m.as_ref().map(|m| (m.every, m.chosen.contains(name))))?;
    if !(every || chosen) || recovery::other_threads() { return None; }
    if every { return Some(PoolSlot::unbounded()); }
    let slot = (leap_sys::memory::available_memory() >= crate::build::checkpoint::LANE_MEMORY)
        .then(|| recovery::proof_slots(recovery::module_width(), 1).pop()).flatten();
    if slot.is_none() { FORKS.with_borrow_mut(|f| f.1 += 1); }
    slot
}

/// Fork the proof of `name`. The child holds `slot` until it ends.
pub(in crate::elab) fn fork(name: String, mut slot: PoolSlot) -> Result<Side, String> {
    let ((proof, proof_end), (log, log_end)) = (part(&name)?, part(&name)?);
    let began = Instant::now();
    match crate::build::recovery::fork_child("a proof's process") {
        crate::build::recovery::Forked::Child => {
            crate::build::recovery::leave_lane();
            lean_rt::obj::after_fork();
            crate::elab::allocator_after_fork();
            RUNNING.with_borrow_mut(|r| r.clear());
            // The module's own hook leaves the panic for the build's parent, and unwinding would end in the module's
            // recovery. A child that is gone without an answer is enough for the owner.
            std::panic::set_hook(Box::new(|info| {
                eprintln!("a proof's process: {info}");
                leap_sys::process::exit_now(101)
            }));
            WRITER.set(Some(Writer { name, proof: Some(proof_end), log: Some(log_end), sender: None, began, cpu: thread_time(), _slot: slot }));
            Ok(Side::Child)
        }
        crate::build::recovery::Forked::Parent(_, pid) => {
            slot.disarm();
            note(&name, 0.0);
            RUNNING.with_borrow_mut(|r| {
                r.retain(|pid| !crate::build::recovery::exited(pid));
                r.push(pid);
            });
            FORKS.with_borrow_mut(|f| { f.0 += 1; f.2 += began.elapsed().as_secs_f64(); });
            Ok(Side::Owner(Receiver { proof, log: Arc::new(log) }))
        }
    }
}

/// In a child whose proof is elaborated: fork the process that sends it. True in that process. A child whose proof
/// started the event loop or a thread cannot fork: it sends the proof itself, which leaves the linting to the owner.
pub(super) fn fork_sender() -> bool {
    if recovery::other_threads() {
        WRITER.with_borrow_mut(|w| drop(w.as_mut().expect("a child").log.take()));
        return true;
    }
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
    if debug() { eprintln!("split sent {}: after {wall:.3} s, {len} bytes{reason}", w.name); }
    leap_sys::process::exit_now(0)
}

/// End the child with its command's messages.
pub(super) fn end(result: Result<(RenderedLog, Observations), String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    let reason = result.as_ref().err().map_or(String::new(), |r| format!(" DECLINED {r}"));
    if let Some(end) = w.proof.take() { write::<(Output, Observations)>(end, &Err(format!("the command ended before its proof{reason}"))); }
    let len = write(w.log.take().expect("an unsent log"), &result);
    if debug() {
        let (wall, cpu) = (w.began.elapsed().as_secs_f64(), thread_time() - w.cpu);
        eprintln!("split child {}: {wall:.3} s, cpu {cpu:.3} s, {len} bytes, {}{reason}", w.name, usage());
    }
    // The sender ends with this process.
    if let Some(sender) = w.sender { while !ended(sender.as_raw_fd(), -1) {} }
    leap_sys::process::exit_now(0)
}

/// End this process, when it is a child, without the answers it still owes: the owner runs the proof.
pub(crate) fn end_if_child() {
    if in_child() { end(Err("its command failed".into())) }
}

/// The seconds this process waited for its children, which a debugged build reports with their other costs.
fn report(module: &str) -> f64 {
    let ((forked, kept, time), (waited, read)) = (FORKS.take(), WAITED.take());
    COUNT.set(forked);
    if debug() && forked + kept > 0 {
        eprintln!("split {module}: cpu {:.3} s, {forked} forks in {time:.4} s, {kept} not, waited {waited:.3} s, read {read:.3} s, {}", thread_time(), usage());
    }
    waited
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

pub(crate) fn debug() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LEAP_TEST_PROOF_DEBUG").is_some())
}

#[cfg(test)]
mod tests {
    use std::os::unix::fs::FileExt;

    #[test]
    fn a_packet_that_its_child_left_unfinished_is_refused() {
        let whole = bincode::serialize(&Ok::<_, String>(vec!["value".to_owned(); 100])).unwrap();
        for len in [0, 1, 7, whole.len() / 2, whole.len() - 1] {
            let (part, (done, file)) = super::part::<Vec<String>>("test").unwrap();
            assert!(!part.ready());
            file.write_all_at(&whole[..len], 0).unwrap();
            // The end of the process closes the pipe, whatever it wrote.
            drop(done);
            assert!(part.ready());
            assert!(part.take().is_err(), "{len} of {} bytes", whole.len());
        }
        let (part, (done, file)) = super::part::<Vec<String>>("test").unwrap();
        file.write_all_at(&whole, 0).unwrap();
        drop(done);
        assert_eq!(part.take().unwrap().len(), 100);
    }
}
