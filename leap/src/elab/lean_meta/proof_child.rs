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
use std::cell::{Cell, RefCell};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::sync::{Arc, Mutex};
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
    pub(super) log: Arc<Part<Log>>,
}

/// A command's messages, what its linters observed outside, and the cells of the module that its child read.
pub(super) type Log = (RenderedLog, Observations, Vec<usize>);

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
            while !self.poll(-1) {}
            WAITED.set(WAITED.get() + began.elapsed().as_secs_f64());
            self.read()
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
    _slot: PoolSlot,
}

thread_local! {
    /// In a child: where its packet goes.
    static WRITER: RefCell<Option<Writer>> = const { RefCell::new(None) };
    /// In an owner: the children that may still run.
    static RUNNING: RefCell<Vec<(i32, OwnedFd)>> = const { RefCell::new(Vec::new()) };
    /// In an owner: the children of its module so far, and the seconds it waited for them.
    static COUNT: Cell<usize> = const { Cell::new(0) };
    static WAITED: Cell<f64> = const { Cell::new(0.0) };
}

pub(in crate::elab) enum Side { Child, Owner(Receiver) }

pub(crate) fn in_child() -> bool { WRITER.with_borrow(|w| w.is_some()) }

/// The most children that run at once for one module.
const CHILDREN: usize = 2;

/// The module this process builds.
struct Module {
    /// The directory of its times, and its name.
    source: Option<(std::path::PathBuf, String)>,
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
    /// Its Lean code changed something outside the process. Building the module again would do so twice, so no proof
    /// gets a child any more.
    wrote: bool,
}

/// The children of the module this process built last.
pub(crate) fn take_count() -> usize { COUNT.take() }

thread_local! { static MODULE: RefCell<Option<Module>> = const { RefCell::new(None) }; }

/// Whether a test wants every proof in a lane in a child: `LEAP_TEST_PROOF_CHILDREN` is `all`, or `unanswered`.
pub(crate) fn every() -> bool { std::env::var_os("LEAP_TEST_PROOF_CHILDREN").is_some_and(|v| v == "all") || none_answers() }

/// Whether a test wants every child to give its proof back (`unanswered`), which then runs from the state at its fork.
pub(super) fn none_answers() -> bool { std::env::var_os("LEAP_TEST_PROOF_CHILDREN").is_some_and(|v| v == "unanswered") }

/// Begin `module`, whose last build left the times in `dir` that choose its children: none when its proofs are to run
/// `in_place`.
pub(crate) fn enter_module(dir: Option<&std::path::Path>, module: &str, in_place: bool) {
    let width = CHILDREN.min(recovery::module_width() - 1);
    let times = dir.and_then(|dir| ProofTimes::read(dir, module));
    let chosen = times.as_ref().filter(|_| !in_place).map(|t| t.choose(width)).unwrap_or_default();
    let source = dir.map(|dir| (dir.to_owned(), module.to_owned()));
    let stay = times.into_iter().flat_map(|t| t.proofs).filter(|p| p.stays).map(|p| p.name).collect();
    MODULE.set(Some(Module { source, chosen, every: every() && !in_place, outcomes: [0; 3], began: Instant::now(), times: ProofTimes::default(), places: FxHashMap::default(), stay, wrote: false }));
}

/// End the module, whose times are for the next build when it was built.
pub(crate) fn leave_module(dir: Option<&std::path::Path>, module: &str, built: bool) {
    stop_children();
    let Some(mut m) = MODULE.take() else { return };
    let waited = WAITED.take();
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

/// How a child's answer begins when its proof changed the state of an environment extension, which no packet carries.
pub(super) const ALTERS: &str = "it changed ";

/// The module's commands went on without something that they would have from `proof` in place: end the process, and
/// have the module built again with its proofs in place. The proof gets no child any more.
pub(super) fn again_in_place(proof: String, why: &str) -> ! { build_again(&proof, |p| p.name == proof, why) }

/// Lean code in the module's process is about to change something outside it. While proofs are `open`, the module can
/// still have to be built again, so that happens now, before the change, and none of its proofs gets a child any more.
pub(super) fn before_write(open: bool) {
    MODULE.with_borrow_mut(|m| if let Some(m) = m { m.wrote = true; });
    if open { build_again("every proof", |_| true, "something changes files or runs a program beside one") }
}

/// End the children that still run, and wait for them: their slots, their memory and their files are the module's.
fn stop_children() {
    for (pid, pidfd) in RUNNING.take() {
        if recovery::exited(&pidfd) { continue; }
        let _ = leap_sys::process::kill_force(pid, false, true);
        ended(pidfd.as_raw_fd(), -1);
        recovery::exited(&pidfd);
    }
}

fn build_again(what: &str, stays: impl Fn(&Proof) -> bool, why: &str) -> ! {
    if in_child() { end(Err("an earlier proof has to run in place".into())) }
    stop_children();
    MODULE.with_borrow(|m| if let Some((dir, module)) = m.as_ref().and_then(|m| m.source.as_ref()) && let Some(mut times) = ProofTimes::read(dir, module) {
        for p in &mut times.proofs { p.stays |= stays(p); }
        times.write(dir, module);
    });
    recovery::again_in_place(what, why)
}

/// In a child: the time noted for its proof.
pub(super) fn sent_time() -> f64 {
    WRITER.with_borrow(|w| {
        let name = &w.as_ref().expect("a child").name;
        MODULE.with_borrow(|m| m.as_ref().and_then(|m| Some(m.times.proofs[*m.places.get(name)?].seconds))).unwrap_or(0.0)
    })
}

/// Whether proofs of this module may run in children.
pub(crate) fn planned() -> bool { !in_child() && MODULE.with_borrow(|m| m.as_ref().is_some_and(|m| !m.wrote && (m.every || !m.chosen.is_empty()))) }

/// One of the machine's lane slots for the proof of `name`, when the proof is to run in a child and there is room.
pub(in crate::elab) fn admit(name: &str) -> Option<PoolSlot> {
    if in_child() { return None; }
    let (every, chosen) = MODULE.with_borrow(|m| m.as_ref().filter(|m| !m.wrote).map(|m| (m.every, m.chosen.contains(name))))?;
    if !(every || chosen) || recovery::other_threads() { return None; }
    if every { return Some(PoolSlot::unbounded()); }
    if leap_sys::memory::available_memory() < crate::build::checkpoint::LANE_MEMORY { return None; }
    recovery::proof_slots(recovery::module_width(), 1).pop()
}

/// Fork the proof of `name`. The child holds `slot` until it ends.
pub(in crate::elab) fn fork(name: String, mut slot: PoolSlot) -> Result<Side, String> {
    let ((proof, proof_end), (log, log_end)) = (part(&name)?, part(&name)?);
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
            WRITER.set(Some(Writer { name, proof: Some(proof_end), log: Some(log_end), sender: None, _slot: slot }));
            Ok(Side::Child)
        }
        crate::build::recovery::Forked::Parent(pid, pidfd) => {
            slot.disarm();
            note(&name, 0.0);
            RUNNING.with_borrow_mut(|r| {
                r.retain(|(_, pidfd)| !crate::build::recovery::exited(pidfd));
                r.push((pid, pidfd));
            });
            COUNT.set(COUNT.get() + 1);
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

fn write<T: serde::Serialize>((done, file): End, result: &Result<T, String>) {
    let bytes = bincode::serialize(result).unwrap_or_else(|e| bincode::serialize(&Err::<T, _>(e.to_string())).expect("a reason"));
    // A result that is not whole is none.
    let _ = file.write_all_at(&bytes, 0);
    drop(done);
}

/// End the sender with the proof.
pub(super) fn send(result: Result<(Output, Observations), String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    write(w.proof.take().expect("an unsent proof"), &result);
    leap_sys::process::exit_now(0)
}

/// End the child with its command's messages.
pub(super) fn end(result: Result<Log, String>) -> ! {
    let mut w = WRITER.take().expect("a child");
    if let Some(end) = w.proof.take() {
        let reason = result.as_ref().err().map_or("the command ended before its proof", String::as_str);
        write::<(Output, Observations)>(end, &Err(reason.into()));
    }
    write(w.log.take().expect("an unsent log"), &result);
    // The sender ends with this process.
    if let Some(sender) = w.sender { while !ended(sender.as_raw_fd(), -1) {} }
    leap_sys::process::exit_now(0)
}

/// End this process, when it is a child, without the answers it still owes: the owner runs the proof.
pub(crate) fn end_if_child() {
    if in_child() { end(Err("its command failed".into())) }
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
