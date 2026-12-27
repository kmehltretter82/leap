//! Child processes as Lean's runtime starts and ends them (`IO.Process.spawn`, `Child.wait`, `Child.kill`), process
//! forking/waiting/polling/signals/env for the build driver, and exit/terminal queries.
use crate::stdio::errno;
use crate::{perf::Counter, stdio::Stream, uv};
use std::ffi::{CString, OsStr};
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::process::ExitStatusExt;
use std::path::PathBuf;
use std::process::ExitStatus;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, Once, OnceLock};
use std::time::Instant;

/// Standard streams of a Lean child. The parent's pipe ends are regular Lean file handles.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stdio { Piped, Inherit, Null }

pub struct Spawned {
    pub child: Arc<Child>,
    pub ours: [Option<Stream>; 3],
}

/// Errors during pipe setup have no filename. A launch error needs the command or working directory.
#[derive(Debug)]
pub enum SpawnError { Pipe(i32), Launch(i32) }

#[derive(Clone, Copy)]
pub struct Exit {
    pub code: u32,
    pub signal: bool,
    pub instructions: u64,
}

/// Monotonic reap counter stamped on each child exit by the observer thread. Synchronous event-loop callbacks
/// capture the current epoch on entry and ignore reaps stamped later, matching stock Lean where child exit
/// callbacks run on the event loop thread and cannot observe exits that happen during a callback.
static REAP_EPOCH: AtomicU64 = AtomicU64::new(0);

/// Current process-wide child reap epoch.
pub fn reap_epoch() -> u64 { REAP_EPOCH.load(Ordering::Acquire) }

/// The process object retains the exit status and its reap epoch after the observer has reaped the child.
pub struct Child {
    pub pid: i32,
    setsid: bool,
    exit: Mutex<Option<(u64, Result<Exit, i32>)>>,
    exited: Condvar,
}

impl Child {
    pub fn wait(&self) -> Result<Exit, i32> {
        self.exited.wait_while(self.exit.lock().unwrap(), |s| s.is_none()).unwrap().unwrap().1
    }

    pub fn try_wait(&self) -> Option<Result<Exit, i32>> {
        self.exit.lock().unwrap().map(|(_, exit)| exit)
    }

    /// Non-blocking exit check restricted to children reaped at or before `max_epoch`.
    pub fn try_wait_before(&self, max_epoch: u64) -> Option<Result<Exit, i32>> {
        self.exit.lock().unwrap().filter(|&(at, _)| at <= max_epoch).map(|(_, exit)| exit)
    }

    pub fn kill(&self, force: bool) -> Result<(), i32> {
        let exit = self.exit.lock().unwrap();
        // A group can outlive its leader. A build worker doesn't own the parent's children.
        if matches!(*exit, Some((_, Err(_)))) || (!self.setsid && exit.is_some()) { return Ok(()); }
        let result = kill_force(self.pid, self.setsid, force);
        match result { Err(libc::ESRCH) => Ok(()), r => r }
    }
}

// Lean's runtime/uv/process.cpp. The Linux libuv ABI uses a pointer-sized union for the
// descriptor or stream, and uid_t/gid_t for the last two fields of uv_process_options_t.
#[repr(C)]
struct StdioContainer {
    flags: i32,
    fd: usize,
}

#[repr(C)]
struct ProcessOptions {
    exit_cb: Option<extern "C" fn(*mut uv::uv_handle_t, i64, i32)>,
    file: *const libc::c_char,
    args: *const *const libc::c_char,
    env: *const *const libc::c_char,
    cwd: *const libc::c_char,
    flags: u32,
    stdio_count: i32,
    stdio: *mut StdioContainer,
    uid: libc::uid_t,
    gid: libc::gid_t,
}

unsafe extern "C" {
    fn uv_spawn(l: *mut uv::uv_loop_t, h: *mut uv::uv_handle_t, options: *const ProcessOptions) -> i32;
    fn uv_process_get_pid(h: *mut uv::uv_handle_t) -> i32;
    fn uv_loop_close(l: *mut uv::uv_loop_t) -> i32;
    #[cfg(target_os = "macos")]
    fn csops(pid: libc::pid_t, ops: libc::c_uint, useraddr: *mut libc::c_void, usersize: libc::size_t) -> libc::c_int;
    #[cfg(target_os = "macos")]
    fn task_set_exception_ports(
        task: libc::mach_port_t,
        exception_mask: u32,
        new_port: libc::mach_port_t,
        behavior: libc::c_int,
        new_flavor: libc::c_int,
    ) -> libc::kern_return_t;
    #[cfg(all(target_os = "macos", test))]
    fn task_get_exception_ports(
        task: libc::mach_port_t,
        exception_mask: u32,
        masks: *mut u32,
        masks_cnt: *mut libc::mach_msg_type_number_t,
        old_handlers: *mut libc::mach_port_t,
        old_behaviors: *mut libc::c_int,
        old_flavors: *mut libc::c_int,
    ) -> libc::kern_return_t;
    #[cfg(all(target_os = "macos", test))]
    fn mach_port_allocate(task: libc::mach_port_t, right: u32, name: *mut libc::mach_port_t) -> libc::kern_return_t;
    #[cfg(all(target_os = "macos", test))]
    fn mach_port_insert_right(task: libc::mach_port_t, name: libc::mach_port_t, poly: libc::mach_port_t, poly_poly: u32) -> libc::kern_return_t;
    #[cfg(target_os = "macos")]
    fn mach_port_deallocate(task: libc::mach_port_t, name: libc::mach_port_t) -> libc::kern_return_t;
    #[cfg(target_os = "macos")]
    fn leap_main_thread_port() -> u32;
    #[cfg(target_os = "macos")]
    fn csr_get_active_config(config: *mut u32) -> libc::c_int;
}

/// libuv starts the children. A Linux pidfd stays readable from exit to reap, even if the
/// observer has to stop for a build fork. Only the original parent resumes observation.
struct Watch {
    child: Arc<Child>,
    pidfd: PidFd,
    counter: Counter,
}

struct WatchList {
    children: Vec<Watch>,
    wake: Option<io::PipeWriter>,
    notified: bool,
}

impl WatchList {
    // At most one byte is outstanding. In particular a fork never waits for EOF
    // on a pipe whose writer might have been inherited by a clone helper.
    fn notify(&mut self) -> io::Result<()> {
        use std::io::Write;
        if let Some(tx) = &mut self.wake && !self.notified {
            tx.write_all(&[1])?;
            self.notified = true;
        }
        Ok(())
    }
}

static WATCHES: Mutex<WatchList> = Mutex::new(WatchList { children: Vec::new(), wake: None, notified: false });
/// Serializes launches and build forks. The observer never takes this lock, so the owner can join it.
type Observer = Option<std::thread::JoinHandle<()>>;
static OBSERVER: Mutex<Observer> = Mutex::new(None);

/// Active process handles count towards Lean's `Std.Internal.UV.Loop.alive`.
pub fn children_active() -> bool { !WATCHES.lock().unwrap().children.is_empty() }

fn observe_children(mut rx: io::PipeReader) {
    use std::io::Read;
    let mut fds = Vec::new();
    loop {
        {
            let mut list = WATCHES.lock().unwrap();
            if list.wake.is_none() || list.children.is_empty() {
                list.wake = None;
                return;
            }
            if list.notified {
                rx.read_exact(&mut [0]).unwrap();
                list.notified = false;
            }
            fds.clear();
            let input = |fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 };
            fds.push(input(rx.as_raw_fd()));
            fds.extend(list.children.iter().map(|w| input(w.pidfd.as_raw_fd())));
        }
        // While we poll, a launcher can only append. A fork wakes us to stop.
        poll_fds(&mut fds, -1).expect("poll child processes");
        let mut list = WATCHES.lock().unwrap();
        for (i, fd) in fds[1..].iter().enumerate().rev() {
            if fd.revents == 0 { continue; }
            let w = list.children.swap_remove(i);
            // Hold the status lock from before waitpid until publication. Child.kill takes the
            // same lock, so a signal can never hit a pid that has become available for reuse.
            let mut exit = w.child.exit.lock().unwrap();
            let status = wait(w.child.pid);
            let instructions = w.counter.close();
            let reaped_at = REAP_EPOCH.fetch_add(1, Ordering::AcqRel) + 1;
            *exit = Some((reaped_at, status.map(|s| Exit {
                code: if libc::WIFEXITED(s) { libc::WEXITSTATUS(s) as u32 } else { 128 + libc::WTERMSIG(s) as u32 },
                signal: !libc::WIFEXITED(s),
                instructions,
            })));
            w.child.exited.notify_all();
        }
    }
}

fn start_observer(thread: &mut Observer, list: &mut WatchList) -> io::Result<()> {
    if list.wake.is_some() { return list.notify(); }
    if let Some(old) = thread.take() { old.join().unwrap(); }
    let (rx, tx) = io::pipe()?;
    *thread = Some(std::thread::Builder::new().name("leap-process".into()).spawn(move || observe_children(rx))?);
    list.wake = Some(tx);
    list.notified = false;
    Ok(())
}

/// Run the child with libuv's signal dispositions, session, environment and PATH search.
pub fn spawn(argv: Vec<CString>, env: Vec<CString>, cwd: Option<CString>, setsid: bool, modes: [Stdio; 3]) -> Result<Spawned, SpawnError> {
    use std::os::fd::IntoRawFd;
    if argv.is_empty() { return Err(SpawnError::Launch(libc::EINVAL)); }
    let mut thread = OBSERVER.lock().unwrap();
    let mut ours = [None, None, None];
    let mut ends: [Option<OwnedFd>; 3] = [None, None, None];
    for (i, mode) in modes.iter().enumerate() {
        if *mode == Stdio::Piped {
            let (rx, tx) = io::pipe().map_err(|e| SpawnError::Pipe(e.raw_os_error().unwrap_or(libc::EMFILE)))?;
            let parent = if i == 0 {
                ends[i] = Some(rx.into());
                Stream::of_fd(tx.into_raw_fd(), c"wb")
            } else {
                ends[i] = Some(tx.into());
                Stream::of_fd(rx.into_raw_fd(), c"rb")
            };
            ours[i] = Some(parent.map_err(SpawnError::Pipe)?);
        }
    }
    let counter = Counter::start();
    let pid = {
        let mut stdio = [0, 1, 2].map(|i| StdioContainer {
            flags: if modes[i] == Stdio::Null { 0 } else { 2 }, // UV_IGNORE or UV_INHERIT_FD
            fd: ends[i].as_ref().map_or(i, |e| e.as_raw_fd() as usize),
        });
        let ptrs = |args: &[CString]| args.iter().map(|s| s.as_ptr()).chain([std::ptr::null()]).collect::<Vec<_>>();
        let args = ptrs(&argv);
        let envp = ptrs(&env);
        let mut opts = ProcessOptions {
            exit_cb: None, file: args[0], args: args.as_ptr(), env: envp.as_ptr(),
            cwd: cwd.as_ref().map_or(std::ptr::null(), |d| d.as_ptr()),
            flags: if setsid { 8 } else { 0 }, // UV_PROCESS_DETACHED
            stdio_count: 3, stdio: stdio.as_mut_ptr(), uid: 0, gid: 0,
        };
        let launch = |options: &ProcessOptions| {
            const UV_PROCESS: i32 = 10;
            let mut storage = vec![0u128; uv::uv_loop_size().div_ceil(16)];
            let l = storage.as_mut_ptr().cast();
            // SAFETY: libuv's sizes and aligned storage, with strings, arrays and fds live
            // through uv_spawn. Close the handle before ever polling this loop: that removes
            // its SIGCHLD watcher, leaving waitpid exclusively to the pidfd observer.
            unsafe {
                let err = uv::uv_loop_init(l);
                if err != 0 { return Err(-err); }
                let h = libc::malloc(uv::uv_handle_size(UV_PROCESS));
                if h.is_null() {
                    uv_loop_close(l);
                    return Err(libc::ENOMEM);
                }
                let err = uv_spawn(l, h, options);
                let result = if err == 0 { Ok(uv_process_get_pid(h)) } else { Err(-err) };
                uv::UvHandle::of_callback(h).close();
                uv::uv_run(l, 0);
                assert_eq!(uv_loop_close(l), 0);
                result
            }
        };
        let result = match launch(&opts) {
            Err(libc::ENOEXEC) => retry_with_shell(&mut opts, &argv, &env, launch),
            other => other,
        };
        drop(ends);
        result.map_err(SpawnError::Launch)?
    };
    let child = Arc::new(Child { pid, setsid, exit: Mutex::new(None), exited: Condvar::new() });
    let register = pidfd_open(pid).and_then(|pidfd| {
        let mut list = WATCHES.lock().unwrap();
        start_observer(&mut thread, &mut list)?;
        list.children.push(Watch { child: child.clone(), pidfd, counter });
        Ok(())
    });
    if let Err(e) = register {
        kill_and_reap(pid);
        return Err(SpawnError::Launch(e.raw_os_error().unwrap_or(libc::EIO)));
    }
    Ok(Spawned { child, ours })
}

/// On ENOEXEC, find the actual executable by retrying the PATH search. An executable whose
/// interpreter is missing fails with ENOENT and must not be passed to the shell.
fn retry_with_shell<T>(opts: &mut ProcessOptions, argv: &[CString], env: &[CString],
    launch: impl Fn(&ProcessOptions) -> Result<T, i32>) -> Result<T, i32> {
    let program = argv[0].as_bytes();
    let shell = |opts: &mut ProcessOptions| {
        let args: Vec<_> = [c"/bin/sh".as_ptr(), opts.file].into_iter()
            .chain(argv[1..].iter().map(|s| s.as_ptr())).chain([std::ptr::null()]).collect();
        opts.file = args[0];
        opts.args = args.as_ptr();
        launch(opts)
    };
    if program.contains(&b'/') { return shell(opts); }
    let path = env.iter().find_map(|e| e.as_bytes().strip_prefix(b"PATH=")).unwrap_or(b"/bin:/usr/bin");
    let mut error = libc::ENOENT;
    let mut denied = false;
    for dir in path.split(|&c| c == b':').filter(|d| d.len() < libc::PATH_MAX as usize) {
        let dir = if dir.is_empty() { b"." } else { dir };
        let file = CString::new([dir, b"/", program].concat()).unwrap();
        opts.file = file.as_ptr();
        match launch(opts) {
            Err(libc::ENOEXEC) => return shell(opts),
            Err(libc::EACCES) => denied = true,
            Err(e @ (libc::ENOENT | libc::ENOTDIR)) => error = e,
            other => return other,
        }
    }
    Err(if denied { libc::EACCES } else { error })
}

fn waitpid_flags(pid: i32, flags: i32) -> Result<Option<i32>, i32> {
    let mut s = 0;
    loop {
        // SAFETY: `waitpid` writes the status into `s`.
        match unsafe { libc::waitpid(pid, &mut s, flags) } {
            -1 => {
                let err = errno();
                if err == libc::EINTR {
                    continue;
                }
                return Err(err);
            }
            0 => return Ok(None),
            _ => return Ok(Some(s)),
        }
    }
}

/// Wait for child `pid` to end: its wait status, or `errno`.
pub fn wait(pid: i32) -> Result<i32, i32> {
    waitpid_flags(pid, 0).map(|s| s.unwrap_or(0))
}

/// Child `pid`'s wait status when it has ended, `None` while it runs, or `errno`.
pub fn try_wait(pid: i32) -> Result<Option<i32>, i32> {
    waitpid_flags(pid, libc::WNOHANG)
}

/// Construct an [`ExitStatus`] from a raw POSIX wait status word.
pub fn wait_status(raw: i32) -> ExitStatus {
    ExitStatus::from_raw(raw)
}

/// Duplicate descriptor `oldfd` onto `newfd`, which the programs started from now on inherit.
pub fn dup2(oldfd: i32, newfd: i32) -> Result<(), i32> {
    duplicate(oldfd, newfd, false)
}

/// Duplicate descriptor `oldfd` onto another one, `newfd`, which no program inherits.
pub fn dup2_cloexec(oldfd: i32, newfd: i32) -> Result<(), i32> {
    duplicate(oldfd, newfd, true)
}

#[cfg(target_os = "linux")]
fn duplicate(oldfd: i32, newfd: i32, cloexec: bool) -> Result<(), i32> {
    // SAFETY: `dup2` and `dup3` operate only on integer file descriptors.
    let made = unsafe { if cloexec { libc::dup3(oldfd, newfd, libc::O_CLOEXEC) } else { libc::dup2(oldfd, newfd) } };
    if made < 0 { Err(errno()) } else { Ok(()) }
}

#[cfg(not(target_os = "linux"))]
fn duplicate(oldfd: i32, newfd: i32, cloexec: bool) -> Result<(), i32> {
    if cloexec && oldfd == newfd {
        return Err(libc::EINVAL);
    }
    // SAFETY: `dup2` and `fcntl(F_SETFD, FD_CLOEXEC)` operate only on integer file descriptors.
    unsafe {
        if libc::dup2(oldfd, newfd) < 0 {
            return Err(errno());
        }
        if cloexec && libc::fcntl(newfd, libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            return Err(errno());
        }
    }
    Ok(())
}

/// Observed code-signing isolation flags of the macOS kernel worker (`csops(CS_OPS_STATUS)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerIsolation {
    pub cs_flags: u32,
    pub hardened_runtime: bool,
    pub get_task_allow: bool,
}

/// Bit in macOS `csr_get_active_config` indicating SIP debugging (`task_for_pid`) restrictions are disabled (`CSR_ALLOW_TASK_FOR_PID`, XNU `bsd/sys/csr.h`).
#[cfg(target_os = "macos")]
pub const CSR_ALLOW_TASK_FOR_PID: u32 = 1 << 2;

/// Active macOS System Integrity Protection configuration bitmask (`csr_get_active_config`), or `None` if unavailable.
#[cfg(target_os = "macos")]
pub fn macos_sip_config() -> Option<u32> {
    let mut cfg = 0u32;
    // SAFETY: `csr_get_active_config` writes a 4-byte bitmask into `cfg`.
    if unsafe { csr_get_active_config(&mut cfg) } == 0 {
        Some(cfg)
    } else {
        None
    }
}

/// Encoded observed `csops(CS_OPS_STATUS)` word on macOS (`0` = not yet observed, `(1 << 32) | flags` = observed).
#[cfg(target_os = "macos")]
static WORKER_ISOLATION: AtomicU64 = AtomicU64::new(0);

/// Observed code-signing isolation status recorded when `harden_kernel_worker` ran on macOS (`None` on Linux or before hardening).
pub fn kernel_worker_isolation() -> Option<WorkerIsolation> {
    #[cfg(target_os = "macos")]
    {
        const CS_GET_TASK_ALLOW: u32 = 0x0000_0004;
        const CS_RUNTIME: u32 = 0x0001_0000;
        let raw = WORKER_ISOLATION.load(Ordering::Acquire);
        if raw == 0 {
            return None;
        }
        let flags = raw as u32;
        Some(WorkerIsolation {
            cs_flags: flags,
            hardened_runtime: flags & CS_RUNTIME != 0,
            get_task_allow: flags & CS_GET_TASK_ALLOW != 0,
        })
    }
    #[cfg(not(target_os = "macos"))]
    {
        None
    }
}

/// Submit `changes` to kqueue descriptor `kq` without waiting for events.
#[cfg(target_os = "macos")]
fn kevent_register(kq: std::os::fd::RawFd, changes: &[libc::kevent]) -> io::Result<()> {
    // SAFETY: `kq` is a live kqueue fd owned by this process and `changes` is a valid slice of `kevent`s.
    let rc = unsafe { libc::kevent(kq, changes.as_ptr(), changes.len() as libc::c_int, std::ptr::null_mut(), 0, std::ptr::null()) };
    if rc < 0 { Err(io::Error::last_os_error()) } else { Ok(()) }
}

#[cfg(target_os = "macos")]
const EXC_MASK_VALID_USER: u32 = 0x3FFE; // EXC_BAD_ACCESS (1) ..= EXC_CORPSE_NOTIFY (13)

#[cfg(target_os = "macos")]
fn poll_parent_exit(ppid: libc::pid_t) -> ! {
    loop {
        // SAFETY: `getppid` reads the current parent PID without touching memory.
        if unsafe { libc::getppid() } != ppid {
            exit_now(1);
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}

#[cfg(target_os = "linux")]
fn configure_process_prctl(parent: Option<libc::pid_t>, disable_dumpable: bool) -> bool {
    // SAFETY: `prctl(PR_SET_DUMPABLE / PR_SET_PDEATHSIG)` and `getppid` are async-signal-safe and touch no memory.
    unsafe {
        if disable_dumpable && libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0) != 0 {
            return false;
        }
        match parent {
            Some(p) => libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) == 0 && libc::getppid() == p,
            None => true,
        }
    }
}

#[cfg(target_os = "macos")]
#[allow(deprecated)]
fn configure_process_prctl(parent: Option<libc::pid_t>, disable_dumpable: bool) -> bool {
    use std::io::Write as _;
    if disable_dumpable {
        let zero = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        // SAFETY: `setrlimit` reads the initialized `rlimit` struct to disable core dumps.
        if unsafe { libc::setrlimit(libc::RLIMIT_CORE, &zero) } != 0 {
            return false;
        }
        // SAFETY: `ptrace(PT_DENY_ATTACH)` sets `P_LNOATTACH` on this process (blocks `ptrace` attach).
        if unsafe { libc::ptrace(libc::PT_DENY_ATTACH, 0, std::ptr::null_mut(), 0) } != 0 {
            return false;
        }
        const EXCEPTION_DEFAULT: libc::c_int = 1;
        #[cfg(target_arch = "aarch64")]
        const THREAD_STATE_NONE: libc::c_int = 5; // XNU `osfmk/mach/arm/thread_status.h`
        #[cfg(target_arch = "x86_64")]
        const THREAD_STATE_NONE: libc::c_int = 13; // XNU `osfmk/mach/i386/thread_status.h`
        // SAFETY: resets all inherited Mach task exception ports to `MACH_PORT_NULL` (0) on `mach_task_self()`.
        let kr = unsafe {
            task_set_exception_ports(libc::mach_task_self(), EXC_MASK_VALID_USER, 0, EXCEPTION_DEFAULT, THREAD_STATE_NONE)
        };
        if kr != libc::KERN_SUCCESS {
            return false;
        }
        const CS_OPS_STATUS: libc::c_uint = 0;
        let mut flags = 0u32;
        // SAFETY: `csops(CS_OPS_STATUS)` writes a 4-byte status word into `flags`.
        if unsafe { csops(libc::getpid(), CS_OPS_STATUS, (&raw mut flags).cast(), size_of::<u32>()) } == 0 {
            WORKER_ISOLATION.store((1u64 << 32) | u64::from(flags), Ordering::Release);
        } else {
            WORKER_ISOLATION.store(0, Ordering::Release);
        }
    }
    let Some(ppid) = parent else { return true };
    assert_eq!(
        WATCHER_THREAD_PORT.load(Ordering::Acquire),
        0,
        "set_pdeathsig_kill / harden_kernel_worker with parent cannot be armed twice in one process"
    );
    // SAFETY: `getppid` reads the current parent PID without touching memory.
    if unsafe { libc::getppid() } != ppid {
        return false;
    }
    // SAFETY: `kqueue` returns a fresh owned fd when >= 0; `fcntl(FD_CLOEXEC)` marks it close-on-exec.
    let kq_fd = unsafe {
        let kq = libc::kqueue();
        if kq < 0 {
            let _ = writeln!(std::io::stderr(), "[leap-pdeathsig] kqueue failed: errno={}", errno());
            return false;
        }
        let fd = OwnedFd::from_raw_fd(kq);
        if libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            let _ = writeln!(std::io::stderr(), "[leap-pdeathsig] fcntl(FD_CLOEXEC) failed: errno={}", errno());
            return false;
        }
        fd
    };
    let reg = libc::kevent {
        ident: ppid as libc::uintptr_t,
        filter: libc::EVFILT_PROC,
        flags: libc::EV_ADD | libc::EV_ONESHOT,
        fflags: libc::NOTE_EXIT,
        data: 0,
        udata: std::ptr::null_mut(),
    };
    if let Err(e) = kevent_register(kq_fd.as_raw_fd(), &[reg]) {
        let _ = writeln!(std::io::stderr(), "[leap-pdeathsig] kevent register ppid={ppid} failed: {e}");
        return false;
    }
    // Verify `ppid` is still alive after registering `EVFILT_PROC` (`ppid` may be a grandparent when forked by the
    // macOS kernel spawner, so check `pid_alive` rather than `getppid() == ppid`).
    if !pid_alive(ppid as u32, true) {
        return false;
    }
    let ready = Arc::new((Mutex::new(false), Condvar::new()));
    let ready_bg = Arc::clone(&ready);
    let spawned = std::thread::Builder::new().name("leap-parent-watch".into()).spawn(move || {
        WATCHER_THREAD_PORT.store(current_mach_thread(), Ordering::Release);
        {
            let mut started = ready_bg.0.lock().unwrap();
            *started = true;
            ready_bg.1.notify_one();
        }
        let mut ev = libc::kevent { ident: 0, filter: 0, flags: 0, fflags: 0, data: 0, udata: std::ptr::null_mut() };
        loop {
            // SAFETY: `kq_fd` is owned by this thread and `ev` receives at most one event.
            let n = unsafe { libc::kevent(kq_fd.as_raw_fd(), std::ptr::null(), 0, &mut ev, 1, std::ptr::null()) };
            if n < 0 {
                let e = errno();
                if e == libc::EINTR {
                    continue;
                }
                let _ = writeln!(std::io::stderr(), "[leap-parent-watch] kevent error n={n} errno={e} ppid={ppid}");
                poll_parent_exit(ppid);
            }
            if n == 0 {
                continue;
            }
            if (ev.fflags & libc::NOTE_EXIT) != 0 {
                exit_now(1);
            }
            // Registration is `EV_ONESHOT`, so any delivered event consumes it; fall back to `getppid` polling
            // instead of looping back into `kevent` with no watch armed.
            let (filter, flags, fflags, data) = (ev.filter, ev.flags, ev.fflags, ev.data);
            let _ = writeln!(
                std::io::stderr(),
                "[leap-parent-watch] unexpected event filter={filter} flags={flags:#x} fflags={fflags:#x} data={data} ppid={ppid}"
            );
            poll_parent_exit(ppid);
        }
    });
    if spawned.is_err() {
        return false;
    }
    let mut started = ready.0.lock().unwrap();
    while !*started {
        started = ready.1.wait(started).unwrap();
    }
    true
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn configure_process_prctl(parent: Option<libc::pid_t>, disable_dumpable: bool) -> bool {
    let _ = (parent, disable_dumpable);
    true
}

/// Arrange for this child to terminate if `parent` dies; returns `false` if arming failed or `parent` already died.
/// On Linux this uses `PR_SET_PDEATHSIG(SIGKILL)`. On macOS it synchronously registers a `kqueue` `EVFILT_PROC`
/// `NOTE_EXIT` watch on `parent` and runs a `leap-parent-watch` thread that calls `exit_now(1)`; note that unlike
/// Linux `PR_SET_PDEATHSIG`, a `SIGSTOP`-stopped child cannot execute its watcher thread until resumed.
pub fn set_pdeathsig_kill(parent: libc::pid_t) -> bool {
    configure_process_prctl(Some(parent), false)
}

/// Harden the kernel worker process and, when `parent` is provided, arm parent-death termination
/// (see [`set_pdeathsig_kill`]).
/// On Linux, sets `PR_SET_DUMPABLE = 0` so same-user processes cannot attach via `ptrace` or read/write its memory.
/// On macOS, sets `RLIMIT_CORE = 0`, calls `ptrace(PT_DENY_ATTACH)` (blocks `ptrace` attach, not `task_for_pid`),
/// clears inherited Mach task exception ports, and records `csops(CS_OPS_STATUS)` for [`kernel_worker_isolation`];
/// `task_for_pid` access is enforced by macOS code-signing / `taskgated` policy (observed refused to same-user
/// processes without debugging entitlements in all signing modes except `get-task-allow`).
pub fn harden_kernel_worker(parent: Option<libc::pid_t>) -> bool {
    configure_process_prctl(parent, true)
}

fn configure_child_cmd(cmd: &mut std::process::Command, new_pgrp: bool) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        // SAFETY: the hook runs only async-signal-safe `setpgid`, `prctl`, `getppid`, and `_exit`.
        unsafe {
            cmd.pre_exec(move || {
                if new_pgrp && libc::setpgid(0, 0) != 0 {
                    return Err(io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::_exit(1);
                    }
                }
                #[cfg(not(target_os = "linux"))]
                let _ = parent;
                Ok(())
            });
        }
    }
    #[cfg(not(unix))]
    let _ = (cmd, new_pgrp);
}

/// Configure `cmd` so Linux sends `SIGKILL` to the spawned child if the calling parent exits.
pub fn die_with_parent_cmd(cmd: &mut std::process::Command) {
    configure_child_cmd(cmd, false);
}

/// Configure `cmd` to lead its own process group and die with `SIGKILL` if the calling parent exits.
pub fn managed_child_cmd(cmd: &mut std::process::Command) {
    configure_child_cmd(cmd, true);
}

/// Poll `fd` for readability up to `timeout_ms` milliseconds (-1 waits forever); returns `Ok(true)` if ready,
/// `Ok(false)` on timeout, or `Err(io::Error)` on failure.
pub fn poll_read(fd: i32, timeout_ms: i32) -> io::Result<bool> {
    let mut pfd = libc::pollfd { fd, events: libc::POLLIN, revents: 0 };
    poll_fds(std::slice::from_mut(&mut pfd), timeout_ms).map(|n| n > 0)
}

/// Poll `fds` up to `timeout_ms` milliseconds (-1 waits forever), returning the count of ready descriptors.
pub fn poll_fds(fds: &mut [libc::pollfd], timeout_ms: i32) -> io::Result<usize> {
    let started = (timeout_ms > 0).then(std::time::Instant::now);
    let mut remaining = timeout_ms;
    loop {
        // SAFETY: `poll` reads and updates the `fds.len()` elements of `fds`.
        let rc = unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, remaining) };
        if rc >= 0 { return Ok(rc as usize); }
        let err = io::Error::last_os_error();
        if err.kind() != io::ErrorKind::Interrupted { return Err(err); }
        if let Some(t) = started {
            remaining = timeout_ms - t.elapsed().as_millis().min(timeout_ms as u128) as i32;
        }
    }
}

fn kill_signal(pid: i32, group: bool, sig: libc::c_int) -> Result<(), i32> {
    // SAFETY: signals to a process id, no memory involved.
    let r = unsafe { if group { libc::killpg(pid, sig) } else { libc::kill(pid, sig) } };
    if r == -1 { Err(errno()) } else { Ok(()) }
}

/// `SIGKILL` to process `pid`, or to the process group it leads with `group`: `errno` when that fails.
pub fn kill(pid: i32, group: bool) -> Result<(), i32> {
    kill_signal(pid, group, libc::SIGKILL)
}

/// `SIGKILL` (when `force`) or `SIGTERM` to process `pid`, or to its process group with `group`.
pub fn kill_force(pid: i32, group: bool, force: bool) -> Result<(), i32> {
    kill_signal(pid, group, if force { libc::SIGKILL } else { libc::SIGTERM })
}

/// `SIGTERM` to process `pid`, which ends it the way it handles that: `errno` when that fails.
pub fn terminate(pid: i32) -> Result<(), i32> {
    kill_signal(pid, false, libc::SIGTERM)
}

/// End child `pid` and reap it.
pub fn kill_and_reap(pid: i32) {
    let _ = kill(pid, false);
    let _ = wait(pid);
}

/// Whether descriptor `fd` is a terminal.
pub fn isatty(fd: i32) -> bool {
    // SAFETY: a query on a descriptor, no memory involved.
    unsafe { libc::isatty(fd) == 1 }
}

/// End the process at once with exit code `code`, running no exit handlers and not flushing C
/// `stdio` streams (async-signal-safe).
pub fn exit_now(code: i32) -> ! {
    crate::allocator::profile_flush();
    // SAFETY: `_exit` takes no memory and does not return.
    unsafe { libc::_exit(code) }
}

/// Flush libc's `stdout`/`stderr` and tracked output-capable [`crate::stdio::Stream`] buffers
/// via [`crate::stdio::flush_all`] and end the process at once with exit code `code`, running no
/// exit handlers. Must not be called from a signal handler.
pub fn exit_flushing_stdio(code: i32) -> ! {
    crate::stdio::flush_all();
    exit_now(code)
}

/// Clock ticks per second (`_SC_CLK_TCK`).
pub fn clock_ticks_per_sec() -> u64 {
    // SAFETY: `sysconf(_SC_CLK_TCK)` reads a kernel constant with no memory side effects.
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
    assert!(ticks > 0, "invalid _SC_CLK_TCK: {ticks}");
    ticks as u64
}

#[cfg(target_os = "macos")]
static MAIN_THREAD_PORT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
#[cfg(target_os = "macos")]
static WATCHER_THREAD_PORT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

#[cfg(target_os = "macos")]
fn current_mach_thread() -> u32 {
    // SAFETY: `pthread_mach_thread_np(pthread_self())` returns the calling thread's Mach port without taking a ref.
    unsafe { libc::pthread_mach_thread_np(libc::pthread_self()) }
}

#[cfg(target_os = "macos")]
fn main_thread_port() -> u32 {
    let port = MAIN_THREAD_PORT.load(Ordering::Acquire);
    if port != 0 {
        return port;
    }
    // SAFETY: reads the Mach port recorded by `profile.c`'s `__attribute__((constructor))` on the main thread at startup.
    unsafe { leap_main_thread_port() }
}

/// Assert that only this thread (and optionally the main thread waiting on it in `stack::run`, plus on macOS the
/// `leap-parent-watch` thread if armed) exists in this process.
pub fn assert_no_extra_threads(what: &str) {
    #[cfg(target_os = "linux")]
    {
        let main = std::process::id() as libc::pid_t;
        let me: libc::pid_t = std::fs::read_link("/proc/thread-self")
            .expect("this thread's id")
            .file_name()
            .and_then(|t| t.to_str()?.parse().ok())
            .expect("this thread's id");
        let read_threads = || -> Vec<libc::pid_t> {
            std::fs::read_dir("/proc/self/task")
                .expect("this process's threads")
                .flatten()
                .filter_map(|t| t.file_name().to_str()?.parse().ok())
                .collect()
        };
        let mut threads = read_threads();
        if !threads.iter().all(|&t| t == me || t == main) {
            // On Linux, `pthread_join` returns via `CLONE_CHILD_CLEARTID` slightly before the kernel removes
            // the exiting thread's `/proc/self/task/<tid>` entry; wait briefly for the reap to finish without
            // spin-starving the exiting thread under heavy CPU load.
            let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
            let mut spins = 0u32;
            while !threads.iter().all(|&t| t == me || t == main) && std::time::Instant::now() < deadline {
                if spins < 16 {
                    std::thread::yield_now();
                } else {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                spins += 1;
                threads = read_threads();
            }
        }
        assert!(
            threads.iter().all(|&t| t == me || t == main),
            "threads besides the main one when {what}: {threads:?}"
        );
    }
    #[cfg(target_os = "macos")]
    {
        let me = current_mach_thread();
        let main = main_thread_port();
        let watcher = WATCHER_THREAD_PORT.load(Ordering::Acquire);
        let allowed = |t: u32| t == me || (main != 0 && t == main) || (watcher != 0 && t == watcher);
        // SAFETY: `task_threads` allocates a kernel array of `count` Mach thread ports on `mach_task_self()`;
        // each port send right is copied then deallocated with `mach_port_deallocate` and the array freed with `vm_deallocate`.
        #[allow(deprecated)]
        let read_threads = || -> Vec<u32> {
            unsafe {
                let task = libc::mach_task_self();
                let mut list: libc::thread_act_array_t = std::ptr::null_mut();
                let mut count: libc::mach_msg_type_number_t = 0;
                assert_eq!(libc::task_threads(task, &mut list, &mut count), libc::KERN_SUCCESS, "task_threads");
                let mut ports = Vec::with_capacity(count as usize);
                if !list.is_null() {
                    for i in 0..count as usize {
                        let port = *list.add(i);
                        ports.push(port);
                        let _ = mach_port_deallocate(task, port);
                    }
                    let _ = libc::vm_deallocate(
                        task,
                        list as libc::vm_address_t,
                        (count as usize * size_of::<libc::thread_act_t>()) as libc::vm_size_t,
                    );
                }
                ports
            }
        };
        let mut threads = read_threads();
        if !threads.iter().all(|&t| allowed(t)) {
            let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
            let mut spins = 0u32;
            while !threads.iter().all(|&t| allowed(t)) && std::time::Instant::now() < deadline {
                if spins < 16 {
                    std::thread::yield_now();
                } else {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                spins += 1;
                threads = read_threads();
            }
        }
        assert!(
            threads.iter().all(|&t| allowed(t)),
            "threads besides self ({me}), main ({main}) and watcher ({watcher}) when {what}: {threads:?}"
        );
    }
}

/// Fork the process, returning `Ok(None)` in the child and `Ok(Some(pid))` in the parent.
/// Flushes libc `stdout`/`stderr` and tracked output [`crate::stdio::Stream`] buffers first and
/// keeps the stream registry lock held across `fork()` so the child inherits empty buffers and
/// cannot deadlock on a registry lock held by another thread. Callers ensure no background threads
/// hold other locks across the fork.
pub fn fork_process() -> io::Result<Option<libc::pid_t>> {
    fork_quiescent(None)
}

/// Close the observer's wake pipe and join even a retiring thread before checking the
/// thread count. Hold OBSERVER across fork so no launch can race the shutdown.
fn fork_quiescent(what: Option<&str>) -> io::Result<Option<libc::pid_t>> {
    let mut thread = OBSERVER.lock().unwrap();
    if thread.is_some() {
        let mut list = WATCHES.lock().unwrap();
        list.notify()?;
        list.wake = None;
        drop(list);
        thread.take().unwrap().join().unwrap();
    }
    if let Some(what) = what { assert_no_extra_threads(&format!("forking {what}")); }
    let mut list = WATCHES.lock().unwrap();
    let exits: Vec<_> = list.children.iter().map(|w| w.child.exit.lock().unwrap()).collect();
    let _streams_guard = crate::stdio::flush_all_locked();
    // SAFETY: callers close worker pools / verify single-threaded state before calling `fork_process`.
    let res = match unsafe { libc::fork() } {
        -1 => Err(io::Error::last_os_error()),
        0 => {
            #[cfg(target_os = "macos")]
            {
                // After `fork()`, only the calling thread survives in the child.
                MAIN_THREAD_PORT.store(current_mach_thread(), Ordering::Release);
                WATCHER_THREAD_PORT.store(0, Ordering::Release);
                WORKER_ISOLATION.store(0, Ordering::Release);
            }
            crate::allocator::profile_after_fork();
            Ok(None)
        }
        pid => Ok(Some(pid)),
    };
    drop(_streams_guard);
    if matches!(res, Ok(None)) {
        // Children remain the parent's. The worker must neither reap nor signal them.
        for mut exit in exits { *exit = Some((0, Err(libc::ECHILD))); }
        list.children.clear();
    } else {
        drop(exits);
        if !list.children.is_empty() {
            start_observer(&mut thread, &mut list).expect("resume child observer after fork");
        }
    }
    res
}

/// Owned process-exit descriptor (`pidfd` on Linux; `kqueue` on macOS).
/// On macOS, `kqueue` descriptors are closed by the kernel across `fork()`, so `Drop` only closes
/// the descriptor in the creating process (preventing a forked child from closing a newly reused fd).
pub struct PidFd {
    fd: Option<OwnedFd>,
    #[cfg(target_os = "macos")]
    owner_pid: u32,
}

impl PidFd {
    /// Wrap an owned descriptor as a `PidFd` owned by the calling process.
    pub fn from_owned_fd(fd: OwnedFd) -> Self {
        Self {
            fd: Some(fd),
            #[cfg(target_os = "macos")]
            owner_pid: std::process::id(),
        }
    }
}

impl AsRawFd for PidFd {
    fn as_raw_fd(&self) -> std::os::fd::RawFd {
        #[cfg(target_os = "macos")]
        assert_eq!(self.owner_pid, std::process::id(), "PidFd kqueue fd is not valid after fork");
        self.fd.as_ref().expect("PidFd live").as_raw_fd()
    }
}

impl Drop for PidFd {
    fn drop(&mut self) {
        #[cfg(target_os = "macos")]
        if self.owner_pid != std::process::id() {
            std::mem::forget(self.fd.take());
        }
    }
}

/// Fork a build worker child after verifying no extra threads exist; in the child sets `PR_SET_PDEATHSIG(SIGKILL)`
/// (exiting if the parent already died) and returns `Ok(None)`; in the parent returns `Ok(Some((pid, pidfd)))`.
pub fn fork_child_pidfd(what: &str) -> io::Result<Option<(libc::pid_t, PidFd)>> {
    let main = std::process::id() as libc::pid_t;
    match fork_quiescent(Some(what))? {
        None => {
            if !set_pdeathsig_kill(main) {
                exit_now(1);
            }
            Ok(None)
        }
        Some(pid) => Ok(Some((pid, pidfd_open(pid)?))),
    }
}

/// A descriptor watching process `pid` that polls readable once it has exited: Linux `pidfd_open`.
#[cfg(target_os = "linux")]
pub fn pidfd_open(pid: libc::pid_t) -> io::Result<PidFd> {
    // SAFETY: `pidfd_open` returns a fresh owned fd when >= 0.
    unsafe {
        let fd = libc::syscall(libc::SYS_pidfd_open, pid, 0);
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(PidFd::from_owned_fd(OwnedFd::from_raw_fd(fd as i32)))
    }
}

/// A descriptor watching process `pid` that polls readable once it has exited: a macOS `kqueue` registered for
/// `EVFILT_PROC` `NOTE_EXIT` (pre-triggered via `EVFILT_USER` if `pid` already exited).
#[cfg(target_os = "macos")]
pub fn pidfd_open(pid: libc::pid_t) -> io::Result<PidFd> {
    // SAFETY: `kqueue` returns a fresh owned fd when >= 0; `fcntl(FD_CLOEXEC)` marks it close-on-exec.
    let fd = unsafe {
        let kq = libc::kqueue();
        if kq < 0 {
            return Err(io::Error::last_os_error());
        }
        let fd = OwnedFd::from_raw_fd(kq);
        if libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            return Err(io::Error::last_os_error());
        }
        fd
    };
    let reg = libc::kevent {
        ident: pid as libc::uintptr_t,
        filter: libc::EVFILT_PROC,
        flags: libc::EV_ADD | libc::EV_ONESHOT,
        fflags: libc::NOTE_EXIT,
        data: 0,
        udata: std::ptr::null_mut(),
    };
    if let Err(err) = kevent_register(fd.as_raw_fd(), &[reg]) {
        if err.raw_os_error() == Some(libc::ESRCH) {
            // Process already exited before registration: pre-trigger an EVFILT_USER event carrying `pid`
            // so `poll()` sees POLLIN immediately and `pidfd_exited` can reap `pid`.
            let user = [
                libc::kevent {
                    ident: pid as libc::uintptr_t,
                    filter: libc::EVFILT_USER,
                    flags: libc::EV_ADD | libc::EV_ONESHOT,
                    fflags: 0,
                    data: 0,
                    udata: std::ptr::null_mut(),
                },
                libc::kevent {
                    ident: pid as libc::uintptr_t,
                    filter: libc::EVFILT_USER,
                    flags: 0,
                    fflags: libc::NOTE_TRIGGER,
                    data: 0,
                    udata: std::ptr::null_mut(),
                },
            ];
            kevent_register(fd.as_raw_fd(), &user)?;
        } else {
            return Err(err);
        }
    }
    Ok(PidFd::from_owned_fd(fd))
}

/// Non-blocking check whether the child referenced by `pidfd` has exited (reaping it if so).
#[cfg(target_os = "linux")]
pub fn pidfd_exited(pidfd: &PidFd) -> bool {
    let fd = pidfd.as_raw_fd();
    // SAFETY: `waitid` writes a zeroed `siginfo_t`.
    unsafe {
        let mut info: libc::siginfo_t = std::mem::zeroed();
        libc::waitid(libc::P_PIDFD, fd as libc::id_t, &mut info, libc::WEXITED | libc::WNOHANG) == 0 && info.si_pid() != 0
    }
}

/// Non-blocking check whether the child referenced by `pidfd` has exited (reaping it with a blocking `waitpid`
/// once `NOTE_EXIT` / `EVFILT_USER` fires so no zombie is left if XNU posts `NOTE_EXIT` before the child is waitable).
#[cfg(target_os = "macos")]
pub fn pidfd_exited(pidfd: &PidFd) -> bool {
    let fd = pidfd.as_raw_fd();
    let mut ev = libc::kevent { ident: 0, filter: 0, flags: 0, fflags: 0, data: 0, udata: std::ptr::null_mut() };
    let zero = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: `fd` is a live kqueue descriptor owned by this process; `kevent` reads at most one queued event.
    let n = unsafe { libc::kevent(fd, std::ptr::null(), 0, &mut ev, 1, &zero) };
    if n == 1 {
        let _ = wait(ev.ident as libc::pid_t);
        true
    } else {
        false
    }
}

/// Whether process `pid` shares its virtual memory space (`KCMP_VM`) with `parent`.
#[cfg(target_os = "linux")]
pub fn shares_vm(pid: u32, parent: u32) -> io::Result<bool> {
    const KCMP_VM: libc::c_int = 1;
    // SAFETY: `kcmp(pid, parent, KCMP_VM, 0, 0)` compares two process address spaces without touching user memory.
    let cmp = unsafe { libc::syscall(libc::SYS_kcmp, pid, parent, KCMP_VM, 0usize, 0usize) };
    if cmp < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(cmp == 0)
    }
}

/// Set an environment variable when no concurrent worker threads are running.
pub fn set_env_var(key: impl AsRef<OsStr>, value: impl AsRef<OsStr>) {
    assert_no_extra_threads("updating environment variables");
    // SAFETY: verified no concurrent worker threads exist (at most the parked main thread in `stack::run`).
    unsafe {
        std::env::set_var(key, value);
    }
}

/// Remove an environment variable when no concurrent worker threads are running.
pub fn remove_env_var(key: impl AsRef<OsStr>) {
    assert_no_extra_threads("removing environment variables");
    // SAFETY: verified no concurrent worker threads exist (at most the parked main thread in `stack::run`).
    unsafe {
        std::env::remove_var(key);
    }
}

/// The resolver can be waiting for a batch of concurrent checkouts. Each has
/// its own process group, visited without a lock from the signal handler.
pub const SOURCE_FETCHES: usize = 4;
const MANAGED_CHILDREN: usize = 1 + SOURCE_FETCHES;
static ACTIVE_CHILDREN: [AtomicI32; MANAGED_CHILDREN] = [const { AtomicI32::new(0) }; MANAGED_CHILDREN];
static JOINING_CHILDREN: AtomicBool = AtomicBool::new(false);
static RECEIVED_SIGNAL: AtomicI32 = AtomicI32::new(0);
static SIGNALS_INSTALLED: Once = Once::new();
/// The origin of the times of signals, set before the handlers are installed.
static SIGNAL_CLOCK: OnceLock<Instant> = OnceLock::new();
/// When the first signal came, in ms from [`SIGNAL_CLOCK`]; [`NO_SIGNAL`] before.
static FIRST_SIGNAL: AtomicU64 = AtomicU64::new(NO_SIGNAL);
const NO_SIGNAL: u64 = u64::MAX;
/// Signals this close, in ms, are one request: `timeout` signals its command and then the group the command is in.
const SAME_REQUEST: u64 = 1000;

/// What a signal is, of those a process gets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Signal { First, Duplicate, Again }

/// What the signal is that comes at `now`, in ms, `first` having the time of the first. Handlers that run at once on
/// several threads agree on one first, whose time each of them sees.
fn signal_at(first: &AtomicU64, now: u64) -> Signal {
    match first.compare_exchange(NO_SIGNAL, now, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => Signal::First,
        Err(first) if now.saturating_sub(first) < SAME_REQUEST => Signal::Duplicate,
        Err(_) => Signal::Again,
    }
}

extern "C" fn handle_termination_signal(sig: libc::c_int) {
    let now = SIGNAL_CLOCK.get().map_or(0, |clock| clock.elapsed().as_millis() as u64);
    let signal = signal_at(&FIRST_SIGNAL, now);
    // The first one's handler does all there is to do, and the process may be past its children, at its cleanups.
    if signal == Signal::Duplicate { return; }
    RECEIVED_SIGNAL.store(sig, Ordering::Release);
    let mut active = false;
    for slot in &ACTIVE_CHILDREN {
        let pgid = slot.load(Ordering::Acquire);
        if pgid > 0 {
            active = true;
            let _ = kill(pgid, true);
        }
    }
    // A worker between spawn and registration still has to stop its group.
    // The coordinator handles the signal after every worker has joined.
    if JOINING_CHILDREN.load(Ordering::Acquire) { return; }
    // On a second request, or when no managed child wait loop is active to run cleanups, exit immediately.
    if signal == Signal::Again || !active {
        exit_now(128 + sig);
    }
}

/// Install `SIGINT`/`SIGTERM` handlers that kill any active managed child process group and record the signal.
pub fn install_managed_child_signals() {
    #[cfg(unix)]
    SIGNALS_INSTALLED.call_once(|| {
        SIGNAL_CLOCK.get_or_init(Instant::now);
        // SAFETY: `handle_termination_signal` uses only atomics, `clock_gettime`, `killpg`, and `_exit` (all async-signal-safe).
        unsafe {
            let mut sa: libc::sigaction = std::mem::zeroed();
            sa.sa_sigaction = handle_termination_signal as *const () as usize;
            libc::sigemptyset(&mut sa.sa_mask);
            sa.sa_flags = 0;
            libc::sigaction(libc::SIGINT, &sa, std::ptr::null_mut());
            libc::sigaction(libc::SIGTERM, &sa, std::ptr::null_mut());
        }
    });
}

/// Defer signal exits across concurrent spawns, including the intervals when
/// no child is registered yet. The caller checks the signal on return.
pub fn join_managed_children<T>(work: impl FnOnce() -> T) -> T {
    struct Joining;
    impl Drop for Joining {
        fn drop(&mut self) {
            JOINING_CHILDREN.store(false, Ordering::Release);
        }
    }
    install_managed_child_signals();
    assert!(!JOINING_CHILDREN.swap(true, Ordering::AcqRel));
    let _joining = Joining;
    work()
}

/// Register a managed child while the caller waits for it.
pub fn register_child_pgid(pgid: i32) {
    assert!(pgid > 0);
    assert!(ACTIVE_CHILDREN.iter().any(|slot| slot.compare_exchange(0, pgid, Ordering::AcqRel, Ordering::Acquire).is_ok()));
}

/// Unregister just this child, leaving concurrent process groups armed.
pub fn clear_active_child_pgid(pgid: i32) {
    for slot in &ACTIVE_CHILDREN {
        if slot.compare_exchange(pgid, 0, Ordering::AcqRel, Ordering::Acquire).is_ok() { break; }
    }
}

/// The termination signal received so far (`0` if none).
pub fn received_signal() -> i32 {
    RECEIVED_SIGNAL.load(Ordering::Acquire)
}

static ATEXIT_DIRS: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());
static ATEXIT_INSTALLED: Once = Once::new();

/// Run any directory removals registered with [`remove_dir_at_exit`] now, draining the list so a
/// later `atexit` run or repeated call does not remove them twice.
pub fn run_registered_dir_cleanups() {
    let dirs = std::mem::take(&mut *ATEXIT_DIRS.lock().unwrap_or_else(|e| e.into_inner()));
    for dir in dirs {
        let _ = std::fs::remove_dir_all(dir);
    }
}

extern "C" fn remove_registered_dirs() {
    run_registered_dir_cleanups();
}

/// Register `dir` to be removed recursively when the process exits normally (`atexit`).
pub fn remove_dir_at_exit(dir: PathBuf) {
    ATEXIT_DIRS.lock().unwrap_or_else(|e| e.into_inner()).push(dir);
    ATEXIT_INSTALLED.call_once(|| {
        // SAFETY: `remove_registered_dirs` is an `extern "C" fn()` registered once via `atexit`.
        assert_eq!(unsafe { libc::atexit(remove_registered_dirs) }, 0, "register atexit cleanup");
    });
}

/// Serialize `pipe` + `clone` + closing child-side ends so concurrent clone helpers never inherit each other's pipe ends.
#[cfg(target_os = "linux")]
static CLONE_PIPE_LOCK: Mutex<()> = Mutex::new(());

#[cfg(target_os = "linux")]
#[repr(C)]
struct WaitChildArgs {
    parent: libc::pid_t,
    read_fd: libc::c_int,
    close_fd: libc::c_int,
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct DirtyWriterArgs {
    parent: libc::pid_t,
    req_rx: libc::c_int,
    req_tx: libc::c_int,
    ack_rx: libc::c_int,
    ack_tx: libc::c_int,
    bytes: usize,
}

#[cfg(target_os = "linux")]
#[allow(dead_code)]
enum CloneArgs {
    Wait(Box<WaitChildArgs>),
    Dirty(Box<DirtyWriterArgs>),
}

/// A child started via `libc::clone`, keeping its stack and argument storage alive until reaped.
#[cfg(target_os = "linux")]
pub struct ClonedChild {
    pid: libc::pid_t,
    _stack: Vec<u128>,
    _args: CloneArgs,
    reaped: bool,
}

#[cfg(target_os = "linux")]
impl ClonedChild {
    pub fn pid(&self) -> u32 {
        self.pid as u32
    }

    /// Non-blocking check whether the child has exited, reaping it if so.
    pub fn try_wait(&mut self) -> Result<Option<i32>, i32> {
        if self.reaped {
            return Ok(None);
        }
        match try_wait(self.pid)? {
            Some(status) => {
                self.reaped = true;
                Ok(Some(status))
            }
            None => Ok(None),
        }
    }

    pub fn wait(mut self) -> Result<i32, i32> {
        if self.reaped {
            return Ok(0);
        }
        let res = wait(self.pid);
        if res.is_ok() {
            self.reaped = true;
        }
        res
    }
}

#[cfg(target_os = "linux")]
impl Drop for ClonedChild {
    fn drop(&mut self) {
        if !self.reaped {
            kill_and_reap(self.pid);
        }
    }
}

#[cfg(target_os = "linux")]
extern "C" fn wait_for_parent_fd(arg: *mut libc::c_void) -> libc::c_int {
    // SAFETY: `arg` points to a heap-allocated `WaitChildArgs` kept alive by `ClonedChild` until reaped;
    // the child has its own fd table (`!CLONE_FILES`) and calls only async-signal-safe syscalls.
    unsafe {
        let args = &*(arg as *const WaitChildArgs);
        #[cfg(target_os = "linux")]
        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 || libc::getppid() != args.parent {
            return 1;
        }
        libc::close(args.close_fd);
        let mut byte = 0u8;
        loop {
            let n = libc::read(args.read_fd, (&mut byte as *mut u8).cast(), 1);
            if n >= 0 {
                break;
            }
            if errno() != libc::EINTR {
                return 1;
            }
        }
    }
    0
}

/// Spawn a `clone()` child (optionally sharing `CLONE_VM`) that blocks until the parent writes to or closes the
/// returned pipe writer, then exits. The parent's read end is closed before returning.
#[cfg(target_os = "linux")]
pub fn clone_wait_child(shared_vm: bool) -> io::Result<(ClonedChild, io::PipeWriter)> {
    let flags = if shared_vm { libc::CLONE_VM | libc::SIGCHLD } else { libc::SIGCHLD };
    let mut stack = vec![0u128; 4096];
    let top = stack.as_mut_ptr_range().end;
    let _guard = CLONE_PIPE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (rx, tx) = io::pipe()?;
    let args = Box::new(WaitChildArgs {
        parent: std::process::id() as libc::pid_t,
        read_fd: rx.as_raw_fd(),
        close_fd: tx.as_raw_fd(),
    });
    let arg_ptr = (&*args as *const WaitChildArgs).cast_mut().cast();
    // SAFETY: `wait_for_parent_fd` calls only async-signal-safe syscalls and returns; `ClonedChild` keeps `stack`
    // and `args` alive until the child is reaped.
    let pid = unsafe { libc::clone(wait_for_parent_fd, top.cast(), flags, arg_ptr) };
    drop(rx);
    drop(_guard);
    if pid < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok((ClonedChild { pid, _stack: stack, _args: CloneArgs::Wait(args), reaped: false }, tx))
    }
}

#[cfg(target_os = "linux")]
extern "C" fn dirty_writer_child(arg: *mut libc::c_void) -> libc::c_int {
    // SAFETY: `arg` points to a heap-allocated `DirtyWriterArgs` copied CoW into the child (`!CLONE_VM`)
    // and kept alive by `ClonedChild` until reaped; only async-signal-safe syscalls are used.
    unsafe {
        let args = &*(arg as *const DirtyWriterArgs);
        #[cfg(target_os = "linux")]
        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 || libc::getppid() != args.parent {
            return 1;
        }
        libc::close(args.req_tx);
        libc::close(args.ack_rx);
        let mut byte = 0u8;
        loop {
            let n = libc::read(args.req_rx, (&mut byte as *mut u8).cast(), 1);
            if n == 1 {
                break;
            }
            if n == 0 || errno() != libc::EINTR {
                return 1;
            }
        }
        let block = libc::mmap(
            std::ptr::null_mut(),
            args.bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        if block == libc::MAP_FAILED {
            return 2;
        }
        for page in (0..args.bytes).step_by(4096) {
            std::ptr::write_volatile(block.cast::<u8>().add(page), 1);
        }
        loop {
            let n = libc::write(args.ack_tx, b"x".as_ptr().cast(), 1);
            if n == 1 {
                break;
            }
            if n == 0 || errno() != libc::EINTR {
                return 3;
            }
        }
        libc::close(args.ack_tx);
        loop {
            let n = libc::read(args.req_rx, (&mut byte as *mut u8).cast(), 1);
            if n >= 0 {
                break;
            }
            if errno() != libc::EINTR {
                return 4;
            }
        }
    }
    0
}

/// Spawn a private-VM `clone()` child that waits for a byte on the returned request pipe, maps and touches `bytes`
/// of fresh anonymous memory, writes a byte to the returned ack pipe, and waits for a second byte (or EOF) before
/// exiting. The child-side pipe ends are closed in the parent before returning.
#[cfg(target_os = "linux")]
pub fn clone_dirty_writer_child(bytes: usize) -> io::Result<(ClonedChild, io::PipeWriter, io::PipeReader)> {
    let mut stack = vec![0u128; 4096];
    let top = stack.as_mut_ptr_range().end;
    let _guard = CLONE_PIPE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (req_rx, req_tx) = io::pipe()?;
    let (ack_rx, ack_tx) = io::pipe()?;
    let args = Box::new(DirtyWriterArgs {
        parent: std::process::id() as libc::pid_t,
        req_rx: req_rx.as_raw_fd(),
        req_tx: req_tx.as_raw_fd(),
        ack_rx: ack_rx.as_raw_fd(),
        ack_tx: ack_tx.as_raw_fd(),
        bytes,
    });
    let arg_ptr = (&*args as *const DirtyWriterArgs).cast_mut().cast();
    // SAFETY: `SIGCHLD` without `CLONE_VM` gives the child a private CoW address space where `args` and `stack`
    // remain valid; `ClonedChild` keeps both alive until reaped and `dirty_writer_child` uses only async-signal-safe syscalls.
    let pid = unsafe { libc::clone(dirty_writer_child, top.cast(), libc::SIGCHLD, arg_ptr) };
    drop(req_rx);
    drop(ack_tx);
    drop(_guard);
    if pid < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok((ClonedChild { pid, _stack: stack, _args: CloneArgs::Dirty(args), reaped: false }, req_tx, ack_rx))
    }
}

/// Effective user ID of this process.
pub fn effective_uid() -> u32 {
    rustix::process::geteuid().as_raw()
}

/// Whether the peer connected on `stream` has the same effective user ID as this process (`SO_PEERCRED` on Linux,
/// `getpeereid` on macOS).
pub fn peer_is_self_uid(stream: &std::os::unix::net::UnixStream) -> io::Result<bool> {
    #[cfg(target_os = "linux")]
    {
        let cred = rustix::net::sockopt::socket_peercred(stream).map_err(io::Error::from)?;
        Ok(cred.uid == rustix::process::geteuid())
    }
    #[cfg(target_os = "macos")]
    {
        let mut euid: libc::uid_t = 0;
        let mut egid: libc::gid_t = 0;
        // SAFETY: `getpeereid` writes `euid` and `egid` for the live connected Unix stream descriptor.
        if unsafe { libc::getpeereid(stream.as_raw_fd(), &mut euid, &mut egid) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(euid == rustix::process::geteuid().as_raw())
    }
}

/// Enable kernel credential delivery (`SO_PASSCRED`) on a Linux Unix datagram socket so [`recv_same_uid_dgram`]
/// can verify the sender's effective user ID on every datagram.
#[cfg(target_os = "linux")]
pub fn enable_dgram_passcred(socket: &std::os::unix::net::UnixDatagram) -> io::Result<()> {
    rustix::net::sockopt::set_socket_passcred(socket, true).map_err(io::Error::from)
}

/// Receive one datagram from `socket` into `buf` on Linux, verifying same-UID `SCM_CREDENTIALS` and rejecting
/// truncated messages.
#[cfg(target_os = "linux")]
pub fn recv_same_uid_dgram(
    socket: &std::os::unix::net::UnixDatagram,
    buf: &mut [u8],
) -> io::Result<Option<usize>> {
    use rustix::net::{RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg};
    use std::mem::MaybeUninit;
    let mut iov = [io::IoSliceMut::new(buf)];
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmCredentials(1))];
    let mut control = RecvAncillaryBuffer::new(&mut space);
    let msg = recvmsg(socket, &mut iov, &mut control, RecvFlags::CMSG_CLOEXEC).map_err(io::Error::from)?;
    let self_uid = rustix::process::geteuid();
    let mut same_uid = false;
    for cmsg in control.drain() {
        if let RecvAncillaryMessage::ScmCredentials(cred) = cmsg {
            same_uid = cred.uid == self_uid;
        }
    }
    if same_uid && !msg.flags.intersects(ReturnFlags::TRUNC | ReturnFlags::CTRUNC) {
        Ok(Some(msg.bytes))
    } else {
        Ok(None)
    }
}

/// Receive one datagram from `socket` into `buf`, rejecting truncated (`MSG_TRUNC` / `MSG_CTRUNC`) messages.
/// Does NOT verify sender UID; callers on non-Linux must only call this on sockets bound in a verified `0700`
/// per-user directory (such as `ipc_socket::OwnedDatagram`).
#[cfg(not(target_os = "linux"))]
pub fn recv_untruncated_dgram(
    socket: &std::os::unix::net::UnixDatagram,
    buf: &mut [u8],
) -> io::Result<Option<usize>> {
    use rustix::net::{RecvAncillaryBuffer, RecvFlags, ReturnFlags, recvmsg};
    let mut iov = [io::IoSliceMut::new(buf)];
    let mut control = RecvAncillaryBuffer::default();
    let msg = recvmsg(socket, &mut iov, &mut control, RecvFlags::empty()).map_err(io::Error::from)?;
    if !msg.flags.intersects(ReturnFlags::TRUNC | ReturnFlags::CTRUNC) {
        Ok(Some(msg.bytes))
    } else {
        Ok(None)
    }
}

/// Send one datagram with attached file descriptors (`SCM_RIGHTS`) over a connected Unix datagram socketpair.
pub fn send_dgram_with_fds(
    socket: &std::os::unix::net::UnixDatagram,
    payload: &[u8],
    fds: &[std::os::fd::BorrowedFd<'_>],
) -> io::Result<()> {
    use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
    use std::mem::MaybeUninit;
    assert!(fds.len() <= 8, "too many descriptors for SCM_RIGHTS");
    let iov = [io::IoSlice::new(payload)];
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(8))];
    let mut control = SendAncillaryBuffer::new(&mut space);
    if !fds.is_empty() && !control.push(SendAncillaryMessage::ScmRights(fds)) {
        return Err(io::Error::other("SCM_RIGHTS ancillary buffer overflow"));
    }
    loop {
        match sendmsg(socket, &iov, &mut control, SendFlags::empty()) {
            Ok(n) if n == payload.len() => return Ok(()),
            Ok(n) => return Err(io::Error::other(format!("short datagram send ({n}/{} bytes)", payload.len()))),
            Err(e) if e == rustix::io::Errno::INTR => continue,
            Err(e) => return Err(io::Error::from(e)),
        }
    }
}

/// Receive one datagram and its attached file descriptors (`SCM_RIGHTS`), rejecting truncated messages and marking
/// every received descriptor `FD_CLOEXEC`.
pub fn recv_dgram_with_fds(
    socket: &std::os::unix::net::UnixDatagram,
    buf: &mut [u8],
) -> io::Result<(usize, Vec<OwnedFd>)> {
    use rustix::net::{RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg};
    use std::mem::MaybeUninit;
    let mut iov = [io::IoSliceMut::new(buf)];
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(8))];
    let mut control = RecvAncillaryBuffer::new(&mut space);
    #[cfg(target_os = "linux")]
    let flags = RecvFlags::CMSG_CLOEXEC;
    #[cfg(not(target_os = "linux"))]
    let flags = RecvFlags::empty();
    let msg = loop {
        match recvmsg(socket, &mut iov, &mut control, flags) {
            Ok(m) => break m,
            Err(e) if e == rustix::io::Errno::INTR => continue,
            Err(e) => return Err(io::Error::from(e)),
        }
    };
    if msg.flags.intersects(ReturnFlags::TRUNC | ReturnFlags::CTRUNC) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "truncated SCM_RIGHTS datagram"));
    }
    let mut fds = Vec::new();
    for cmsg in control.drain() {
        if let RecvAncillaryMessage::ScmRights(iter) = cmsg {
            for fd in iter {
                #[cfg(not(target_os = "linux"))]
                rustix::io::fcntl_setfd(&fd, rustix::io::FdFlags::CLOEXEC).map_err(io::Error::from)?;
                fds.push(fd);
            }
        }
    }
    Ok((msg.bytes, fds))
}

/// Canonical path to the running executable. On Linux `std::env::current_exe()` reads `/proc/self/exe` and already
/// resolves symlinks; on macOS `_NSGetExecutablePath` preserves the invoked symlink (such as `bin/leap` -> `leap-elab`),
/// so canonicalize it so subprocesses and release-root lookups see the real binary path.
pub fn current_exe() -> io::Result<PathBuf> {
    let exe = std::env::current_exe()?;
    #[cfg(target_os = "linux")]
    {
        Ok(exe)
    }
    #[cfg(not(target_os = "linux"))]
    {
        Ok(std::fs::canonicalize(&exe).unwrap_or(exe))
    }
}

/// Per-user temporary directory (`confstr(_CS_DARWIN_USER_TEMP_DIR)` on macOS, `std::env::temp_dir()` on Linux).
pub fn user_temp_dir() -> io::Result<PathBuf> {
    #[cfg(not(target_os = "macos"))]
    {
        Ok(std::env::temp_dir())
    }
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::ffi::OsStringExt;
        let mut buf = vec![0u8; 1024];
        // SAFETY: `confstr` writes at most `buf.len()` bytes (including NUL) into `buf`.
        let n = unsafe { libc::confstr(libc::_CS_DARWIN_USER_TEMP_DIR, buf.as_mut_ptr().cast(), buf.len()) };
        if n == 0 || n > buf.len() {
            return Err(io::Error::other("confstr(_CS_DARWIN_USER_TEMP_DIR) failed"));
        }
        let len = buf[..n].iter().position(|&b| b == 0).unwrap_or(n);
        buf.truncate(len);
        Ok(PathBuf::from(std::ffi::OsString::from_vec(buf)))
    }
}

/// Whether process `pid` exists (and, when `ignore_zombie` is true, is not a zombie).
pub fn pid_alive(pid: u32, ignore_zombie: bool) -> bool {
    if pid == 0 || pid > libc::pid_t::MAX as u32 {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        if ignore_zombie {
            std::fs::read_to_string(format!("/proc/{pid}/stat"))
                .is_ok_and(|stat| stat.rsplit_once(')').is_some_and(|(_, rest)| rest.trim_start().chars().next() != Some('Z')))
        } else {
            std::path::Path::new(&format!("/proc/{pid}")).exists()
        }
    }
    #[cfg(target_os = "macos")]
    {
        // SAFETY: `proc_pidinfo(PROC_PIDTBSDINFO)` writes a plain `proc_bsdinfo` struct; `kill(pid, 0)` sends no signal.
        unsafe {
            let mut info: libc::proc_bsdinfo = std::mem::zeroed();
            let rc = libc::proc_pidinfo(
                pid as libc::c_int,
                libc::PROC_PIDTBSDINFO,
                0,
                (&raw mut info).cast(),
                size_of::<libc::proc_bsdinfo>() as libc::c_int,
            );
            if rc >= size_of::<libc::proc_bsdinfo>() as libc::c_int {
                return !ignore_zombie || info.pbi_status != libc::SZOMB;
            }
            libc::kill(pid as libc::pid_t, 0) == 0 || errno() == libc::EPERM
        }
    }
}

/// Resident memory of process `pid` (this process when `None`), in bytes.
pub fn process_rss_bytes(pid: Option<u32>) -> u64 {
    #[cfg(target_os = "linux")]
    {
        let who = pid.map_or_else(|| "self".to_owned(), |p| p.to_string());
        let status = std::fs::read_to_string(format!("/proc/{who}/status")).unwrap_or_default();
        status.lines()
            .find_map(|l| l.strip_prefix("VmRSS:")?.trim().strip_suffix("kB")?.trim().parse::<u64>().ok())
            .unwrap_or(0) * 1024
    }
    #[cfg(target_os = "macos")]
    {
        let pid = pid.unwrap_or_else(std::process::id);
        // SAFETY: `proc_pid_rusage(RUSAGE_INFO_V4)` fills a plain `rusage_info_v4` struct.
        unsafe {
            let mut info: libc::rusage_info_v4 = std::mem::zeroed();
            if libc::proc_pid_rusage(pid as libc::c_int, libc::RUSAGE_INFO_V4, (&raw mut info).cast()) == 0 {
                info.ri_resident_size
            } else {
                0
            }
        }
    }
}

/// Clear `FD_CLOEXEC` on `fd` in the forked child before `exec` (used on macOS to pass the kernel panic pipe without
/// exposing it to unrelated child processes).
#[cfg(target_os = "macos")]
pub fn inherit_fd_in_child(cmd: &mut std::process::Command, fd: std::os::fd::RawFd) {
    use std::os::unix::process::CommandExt;
    // SAFETY: `fcntl(F_GETFD / F_SETFD)` is async-signal-safe and operates only on the child's descriptor table.
    unsafe {
        cmd.pre_exec(move || {
            let flags = libc::fcntl(fd, libc::F_GETFD);
            if flags < 0 {
                return Err(io::Error::last_os_error());
            }
            if libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
}

/// Adopt an inherited pipe file descriptor on macOS: verifies via `fstat` that `fd` is a pipe (`S_IFIFO`) and sets
/// `FD_CLOEXEC` immediately before taking ownership.
#[cfg(target_os = "macos")]
pub fn adopt_inherited_pipe(fd: i32) -> io::Result<std::fs::File> {
    if fd < 3 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "refusing standard descriptor"));
    }
    // SAFETY: `fstat` and `fcntl` inspect/configure `fd`; ownership is taken only after confirming it is a live pipe.
    unsafe {
        let mut st: libc::stat = std::mem::zeroed();
        if libc::fstat(fd, &mut st) != 0 {
            return Err(io::Error::last_os_error());
        }
        if (st.st_mode & libc::S_IFMT) != libc::S_IFIFO {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "descriptor is not a pipe"));
        }
        if libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(std::fs::File::from_raw_fd(fd))
    }
}

/// Whether any process of this effective user has an open descriptor or file mapping at or beneath `path` on macOS.
#[cfg(target_os = "macos")]
pub fn process_holds_macos(path: &std::path::Path) -> io::Result<bool> {
    use std::os::unix::ffi::OsStrExt;
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let prefix = canon.as_os_str().as_bytes();
    let euid = effective_uid();
    let matches_prefix = |raw: &[[libc::c_char; 32]; 32]| -> bool {
        let mut bytes = [0u8; 1024];
        let mut len = 0usize;
        'outer: for chunk in raw {
            for &c in chunk {
                if c == 0 {
                    break 'outer;
                }
                bytes[len] = c as u8;
                len += 1;
            }
        }
        bytes[..len].strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with(b"/"))
    };
    #[repr(C)]
    struct ProcFileInfo {
        fi_openflags: u32,
        fi_status: u32,
        fi_offset: i64,
        fi_type: i32,
        fi_guardflags: u32,
    }
    #[repr(C)]
    struct VnodeFdInfoWithPath {
        pfi: ProcFileInfo,
        pvip: libc::vnode_info_path,
    }
    #[repr(C)]
    struct ProcRegionInfo {
        pri_protection: u32,
        pri_max_protection: u32,
        pri_inheritance: u32,
        pri_flags: u32,
        pri_offset: u64,
        pri_behavior: u32,
        pri_user_wired_count: u32,
        pri_user_tag: u32,
        pri_pages_resident: u32,
        pri_pages_shared_now_private: u32,
        pri_pages_swapped_out: u32,
        pri_pages_dirtied: u32,
        pri_ref_count: u32,
        pri_shadow_depth: u32,
        pri_share_mode: u32,
        pri_private_pages_resident: u32,
        pri_shared_pages_resident: u32,
        pri_obj_id: u32,
        pri_depth: u32,
        pri_address: u64,
        pri_size: u64,
    }
    #[repr(C)]
    struct ProcRegionWithPathInfo {
        prp_prinfo: ProcRegionInfo,
        prp_vip: libc::vnode_info_path,
    }
    const PROC_PIDFDVNODEPATHINFO: libc::c_int = 2;
    const PROC_PIDREGIONPATHINFO: libc::c_int = 8;
    // `proc_listallpids(NULL, 0)` returns the number of PIDs (not bytes).
    // SAFETY: passing NULL queries the estimated PID count without writing memory.
    let npids_est = unsafe { libc::proc_listallpids(std::ptr::null_mut(), 0) };
    if npids_est <= 0 {
        return Ok(false);
    }
    let mut pids = vec![0 as libc::pid_t; npids_est as usize + 64];
    // SAFETY: `pids` is a live mutable buffer of `pids.len() * size_of::<pid_t>()` bytes.
    let count = unsafe {
        libc::proc_listallpids(pids.as_mut_ptr().cast(), (pids.len() * size_of::<libc::pid_t>()) as libc::c_int)
    };
    if count <= 0 {
        return Ok(false);
    }
    let npids = (count as usize).min(pids.len());
    let mut fd_buf: Vec<libc::proc_fdinfo> = Vec::new();
    for &pid in &pids[..npids] {
        if pid <= 0 { continue; }
        // SAFETY: `proc_pidinfo(PROC_PIDTBSDINFO)` writes a plain `proc_bsdinfo` struct.
        let (rc, bsd_uid) = unsafe {
            let mut bsd: libc::proc_bsdinfo = std::mem::zeroed();
            let rc = libc::proc_pidinfo(
                pid, libc::PROC_PIDTBSDINFO, 0, (&raw mut bsd).cast(),
                size_of::<libc::proc_bsdinfo>() as libc::c_int,
            );
            (rc, bsd.pbi_uid)
        };
        if rc < size_of::<libc::proc_bsdinfo>() as libc::c_int || bsd_uid != euid {
            continue;
        }
        // Check open vnode file descriptors.
        // SAFETY: querying buffer size with NULL writes no memory.
        let fd_bytes = unsafe { libc::proc_pidinfo(pid, libc::PROC_PIDLISTFDS, 0, std::ptr::null_mut(), 0) };
        if fd_bytes > 0 {
            let cap = (fd_bytes as usize / size_of::<libc::proc_fdinfo>()) + 16;
            fd_buf.resize(cap, libc::proc_fdinfo { proc_fd: 0, proc_fdtype: 0 });
            // SAFETY: `fd_buf` is a live mutable buffer of `fd_buf.len() * size_of::<proc_fdinfo>()` bytes.
            let got = unsafe {
                libc::proc_pidinfo(
                    pid, libc::PROC_PIDLISTFDS, 0, fd_buf.as_mut_ptr().cast(),
                    (fd_buf.len() * size_of::<libc::proc_fdinfo>()) as libc::c_int,
                )
            };
            if got > 0 {
                let nfds = (got as usize / size_of::<libc::proc_fdinfo>()).min(fd_buf.len());
                for info in &fd_buf[..nfds] {
                    if info.proc_fdtype != libc::PROX_FDTYPE_VNODE as u32 { continue; }
                    // SAFETY: `proc_pidfdinfo(PROC_PIDFDVNODEPATHINFO)` writes a plain `VnodeFdInfoWithPath` struct.
                    let vinfo = unsafe {
                        let mut vinfo: VnodeFdInfoWithPath = std::mem::zeroed();
                        let vrc = libc::proc_pidfdinfo(
                            pid, info.proc_fd, PROC_PIDFDVNODEPATHINFO, (&raw mut vinfo).cast(),
                            size_of::<VnodeFdInfoWithPath>() as libc::c_int,
                        );
                        (vrc >= size_of::<VnodeFdInfoWithPath>() as libc::c_int).then_some(vinfo)
                    };
                    if let Some(vinfo) = vinfo && matches_prefix(&vinfo.pvip.vip_path) {
                        return Ok(true);
                    }
                }
            }
        }
        // Check file-backed VM regions.
        let mut addr: u64 = 0;
        loop {
            // SAFETY: `proc_pidinfo(PROC_PIDREGIONPATHINFO)` writes a plain `ProcRegionWithPathInfo` struct.
            let rinfo = unsafe {
                let mut rinfo: ProcRegionWithPathInfo = std::mem::zeroed();
                let rrc = libc::proc_pidinfo(
                    pid, PROC_PIDREGIONPATHINFO, addr, (&raw mut rinfo).cast(),
                    size_of::<ProcRegionWithPathInfo>() as libc::c_int,
                );
                (rrc >= size_of::<ProcRegionWithPathInfo>() as libc::c_int).then_some(rinfo)
            };
            let Some(rinfo) = rinfo else { break };
            if matches_prefix(&rinfo.prp_vip.vip_path) {
                return Ok(true);
            }
            let next = rinfo.prp_prinfo.pri_address.saturating_add(rinfo.prp_prinfo.pri_size);
            if next <= addr {
                break;
            }
            addr = next;
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::{UnixDatagram, UnixStream};

    #[test]
    fn signals_close_to_each_other_are_one_request() {
        for _ in 0..200 {
            let first = AtomicU64::new(NO_SIGNAL);
            let start = std::sync::Barrier::new(4);
            // After hours of a build, by clocks read in any order.
            let signals: Vec<Signal> = std::thread::scope(|scope| {
                let handlers: Vec<_> = [7_200_000, 7_200_001, 7_200_002, 7_200_000].map(|now| {
                    let (first, start) = (&first, &start);
                    scope.spawn(move || { start.wait(); signal_at(first, now) })
                }).into();
                handlers.into_iter().map(|handler| handler.join().unwrap()).collect()
            });
            assert_eq!(signals.iter().filter(|&&signal| signal == Signal::First).count(), 1);
            assert_eq!(signals.iter().filter(|&&signal| signal == Signal::Duplicate).count(), 3);
        }
        let first = AtomicU64::new(NO_SIGNAL);
        assert_eq!([0, 999, 1000].map(|now| signal_at(&first, now)), [Signal::First, Signal::Duplicate, Signal::Again]);
        let first = AtomicU64::new(NO_SIGNAL);
        assert_eq!([5, 3].map(|now| signal_at(&first, now)), [Signal::First, Signal::Duplicate]);
    }

    /// `timeout`'s second signal can come once the build has ended on the first, while its log is kept.
    #[test]
    fn a_duplicate_signal_does_not_end_the_cleanups() {
        // No process group has this number: `/proc/sys/kernel/pid_max` is at most 2^22.
        const CHILD: i32 = 1 << 23;
        match fork_process().unwrap() {
            None => {
                install_managed_child_signals();
                register_child_pgid(CHILD);
                let _ = terminate(std::process::id() as i32);
                clear_active_child_pgid(CHILD);
                let _ = terminate(std::process::id() as i32);
                exit_now(if received_signal() == libc::SIGTERM { 0 } else { 1 });
            }
            Some(pid) => {
                let status = wait(pid).unwrap();
                assert!(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0, "{status:#x}");
            }
        }
    }

    #[test]
    fn unix_stream_peer_uid_matches_self() {
        let (a, _b) = UnixStream::pair().unwrap();
        assert!(peer_is_self_uid(&a).unwrap());
    }

    #[test]
    fn run_registered_dir_cleanups_removes_and_drains() {
        let dir = std::env::temp_dir().join(format!("leap-sys-cleanup-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(dir.join("sub/file"), b"ok").unwrap();
        remove_dir_at_exit(dir.clone());
        run_registered_dir_cleanups();
        assert!(!dir.exists());
        // Recreating after drain must not be removed by a second cleanup call.
        std::fs::create_dir_all(&dir).unwrap();
        run_registered_dir_cleanups();
        assert!(dir.exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn exit_flushing_stdio_flushes_unclosed_c_streams() {
        let base = std::env::temp_dir().join(format!("leap-sys-flush-{}", std::process::id()));
        let flushed = base.with_extension("flushed");
        let raw = base.with_extension("raw");
        let _ = std::fs::remove_file(&flushed);
        let _ = std::fs::remove_file(&raw);
        let payload = b"buffered c stdio payload";

        let run_child = |path: &std::path::Path, flush: bool| {
            let c_path = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
            match fork_process().unwrap() {
                None => {
                    let stream = crate::stdio::Stream::open(
                        &c_path,
                        libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                        c"wb",
                        true,
                    )
                    .unwrap();
                    let (ok, _) = stream.write(payload);
                    assert!(ok);
                    // Simulate a global Lean handle left open across process exit.
                    std::mem::forget(stream);
                    if flush {
                        exit_flushing_stdio(0);
                    } else {
                        exit_now(0);
                    }
                }
                Some(pid) => {
                    let status = wait(pid).unwrap();
                    assert!(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0);
                }
            }
        };

        run_child(&flushed, true);
        assert_eq!(std::fs::read(&flushed).unwrap(), payload);

        run_child(&raw, false);
        assert!(std::fs::read(&raw).unwrap().is_empty());

        let _ = std::fs::remove_file(&flushed);
        let _ = std::fs::remove_file(&raw);
    }

    #[test]
    fn exit_flushing_stdio_does_not_block_on_locked_reader_stream() {
        use std::io::Write;
        use std::os::fd::IntoRawFd;
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::time::{Duration, Instant};

        let out_path = std::env::temp_dir().join(format!("leap-sys-blocked-flush-{}", std::process::id()));
        let _ = std::fs::remove_file(&out_path);
        let payload = b"flushed alongside blocked reader";

        let pid = match fork_process().unwrap() {
            None => {
                // `r+` registers the stream in `OUTPUT_STREAMS` while a background thread blocks
                // inside `getline`, holding its glibc `FILE*` lock indefinitely.
                let (a, mut b) = UnixStream::pair().unwrap();
                let blocked = Arc::new(crate::stdio::Stream::of_fd(a.into_raw_fd(), c"r+").unwrap());
                let entered = Arc::new(AtomicBool::new(false));
                let b_reader = Arc::clone(&blocked);
                let entered_bg = Arc::clone(&entered);
                std::thread::spawn(move || {
                    let _ = b_reader.get_line();
                    entered_bg.store(true, Ordering::Release);
                    // Blocks forever with `FILE*` lock held because peer `b` stays open.
                    let _ = b_reader.get_line();
                });
                b.write_all(b"go\n").unwrap();
                while !entered.load(Ordering::Acquire) {
                    std::thread::yield_now();
                }
                std::thread::sleep(Duration::from_millis(30));

                let c_path = std::ffi::CString::new(out_path.as_os_str().as_encoded_bytes()).unwrap();
                let out = crate::stdio::Stream::open(
                    &c_path,
                    libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                    c"wb",
                    true,
                )
                .unwrap();
                let (ok, _) = out.write(payload);
                assert!(ok);
                std::mem::forget(out);
                // Keep `b` alive until `_exit` so the reader thread remains blocked.
                std::mem::forget(b);
                exit_flushing_stdio(0);
            }
            Some(pid) => pid,
        };

        let pidfd = pidfd_open(pid).unwrap();
        let deadline = Instant::now() + Duration::from_secs(3);
        let mut exited = false;
        while Instant::now() < deadline {
            if pidfd_exited(&pidfd) {
                exited = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        if !exited {
            kill_and_reap(pid);
            let _ = std::fs::remove_file(&out_path);
            panic!("exit_flushing_stdio hung behind a thread blocked in getline");
        }
        assert_eq!(std::fs::read(&out_path).unwrap(), payload);
        let _ = std::fs::remove_file(&out_path);
    }

    #[test]
    fn fork_flushes_parent_c_streams_so_child_does_not_duplicate() {
        let path = std::env::temp_dir().join(format!("leap-sys-fork-dedup-{}", std::process::id()));
        let _ = std::fs::remove_file(&path);
        match fork_process().unwrap() {
            None => {
                let c_path = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
                let stream = crate::stdio::Stream::open(
                    &c_path,
                    libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                    c"wb",
                    true,
                )
                .unwrap();
                let (ok, _) = stream.write(b"parent-before\n");
                assert!(ok);
                match fork_process().unwrap() {
                    None => {
                        std::mem::forget(stream);
                        exit_flushing_stdio(0);
                    }
                    Some(child) => {
                        let st = wait(child).unwrap();
                        assert!(libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0);
                    }
                }
                let (ok, _) = stream.write(b"parent-after\n");
                assert!(ok);
                std::mem::forget(stream);
                exit_flushing_stdio(0);
            }
            Some(pid) => {
                let st = wait(pid).unwrap();
                assert!(libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0);
            }
        }
        assert_eq!(std::fs::read(&path).unwrap(), b"parent-before\nparent-after\n");
        let _ = std::fs::remove_file(&path);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn unix_dgram_passcred_accepts_same_uid_and_rejects_without_passcred() {
        let (rx, tx) = UnixDatagram::pair().unwrap();
        let mut buf = [0u8; 12];
        let payload = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        // Without SO_PASSCRED no SCM_CREDENTIALS arrives, so the datagram is rejected.
        tx.send(&payload).unwrap();
        assert_eq!(recv_same_uid_dgram(&rx, &mut buf).unwrap(), None);
        // With SO_PASSCRED enabled, same-UID datagram is accepted.
        enable_dgram_passcred(&rx).unwrap();
        tx.send(&payload).unwrap();
        assert_eq!(recv_same_uid_dgram(&rx, &mut buf).unwrap(), Some(12));
        assert_eq!(buf, payload);
        // Oversized (truncated) datagrams are rejected even from the same UID.
        tx.send(&[0x55u8; 16]).unwrap();
        assert_eq!(recv_same_uid_dgram(&rx, &mut buf).unwrap(), None);
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn unix_dgram_untruncated_rejects_oversized() {
        let (rx, tx) = UnixDatagram::pair().unwrap();
        let mut buf = [0u8; 12];
        let payload = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        tx.send(&payload).unwrap();
        assert_eq!(recv_untruncated_dgram(&rx, &mut buf).unwrap(), Some(12));
        assert_eq!(buf, payload);
        tx.send(&[0x55u8; 16]).unwrap();
        assert_eq!(recv_untruncated_dgram(&rx, &mut buf).unwrap(), None);
    }

    #[test]
    fn set_pdeathsig_kill_terminates_child_when_parent_exits() {
        use std::io::{Read, Write};
        let (mut rx, mut tx) = io::pipe().unwrap();
        match fork_process().unwrap() {
            None => {
                drop(rx);
                let parent = std::process::id() as libc::pid_t;
                match fork_process().unwrap() {
                    None => {
                        if !set_pdeathsig_kill(parent) {
                            exit_now(41);
                        }
                        let _ = tx.write_all(&std::process::id().to_le_bytes());
                        drop(tx);
                        std::thread::sleep(std::time::Duration::from_secs(30));
                        exit_now(0);
                    }
                    Some(_grandchild) => {
                        drop(tx);
                        // Wait briefly for grandchild to arm and report its PID, then exit without reaping it.
                        std::thread::sleep(std::time::Duration::from_millis(50));
                        exit_now(0);
                    }
                }
            }
            Some(parent_pid) => {
                drop(tx);
                let mut buf = [0u8; 4];
                rx.read_exact(&mut buf).unwrap();
                let grandchild = u32::from_le_bytes(buf);
                let st = wait(parent_pid).unwrap();
                assert!(libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0);
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
                while pid_alive(grandchild, true) {
                    assert!(
                        std::time::Instant::now() < deadline,
                        "grandchild {grandchild} still alive 5s after parent {parent_pid} exited"
                    );
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    #[allow(deprecated)]
    fn harden_kernel_worker_clears_inherited_exception_ports() {
        // Fork an isolated parent so installing a custom Mach exception port does not affect this test process.
        match fork_process().unwrap() {
            None => {
                const MACH_PORT_RIGHT_RECEIVE: u32 = 1;
                const MACH_MSG_TYPE_MAKE_SEND: u32 = 20;
                const EXC_MASK_BAD_ACCESS: u32 = 1 << 1;
                const EXCEPTION_DEFAULT: libc::c_int = 1;
                #[cfg(target_arch = "aarch64")]
                const THREAD_STATE_NONE: libc::c_int = 5;
                #[cfg(target_arch = "x86_64")]
                const THREAD_STATE_NONE: libc::c_int = 13;
                // SAFETY: allocate a receive+send Mach port on `mach_task_self()` and install it on `EXC_MASK_BAD_ACCESS`.
                let installed = unsafe {
                    let task = libc::mach_task_self();
                    let mut port: libc::mach_port_t = 0;
                    if mach_port_allocate(task, MACH_PORT_RIGHT_RECEIVE, &mut port) != libc::KERN_SUCCESS {
                        exit_now(10);
                    }
                    if mach_port_insert_right(task, port, port, MACH_MSG_TYPE_MAKE_SEND) != libc::KERN_SUCCESS {
                        exit_now(11);
                    }
                    task_set_exception_ports(task, EXC_MASK_BAD_ACCESS, port, EXCEPTION_DEFAULT, THREAD_STATE_NONE)
                };
                if installed != libc::KERN_SUCCESS {
                    exit_now(12);
                }
                match fork_process().unwrap() {
                    None => {
                        if !harden_kernel_worker(None) {
                            exit_now(20);
                        }
                        let mut masks = [0u32; 32];
                        let mut count: libc::mach_msg_type_number_t = 32;
                        let mut handlers = [0 as libc::mach_port_t; 32];
                        let mut behaviors = [0 as libc::c_int; 32];
                        let mut flavors = [0 as libc::c_int; 32];
                        // SAFETY: `task_get_exception_ports` writes at most `count` (32) entries into our stack arrays.
                        let kr = unsafe {
                            task_get_exception_ports(
                                libc::mach_task_self(),
                                EXC_MASK_VALID_USER,
                                masks.as_mut_ptr(),
                                &mut count,
                                handlers.as_mut_ptr(),
                                behaviors.as_mut_ptr(),
                                flavors.as_mut_ptr(),
                            )
                        };
                        if kr != libc::KERN_SUCCESS {
                            exit_now(21);
                        }
                        if handlers[..count as usize].iter().any(|&p| p != 0) {
                            exit_now(22);
                        }
                        exit_now(0);
                    }
                    Some(child) => {
                        let st = wait(child).unwrap();
                        exit_now(if libc::WIFEXITED(st) { libc::WEXITSTATUS(st) } else { 99 });
                    }
                }
            }
            Some(pid) => {
                let st = wait(pid).unwrap();
                assert!(libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0, "status={st:#x} code={}", libc::WEXITSTATUS(st));
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn pidfd_exited_reaps_without_leaving_zombies() {
        for i in 0..1000 {
            let pid = match fork_process().unwrap() {
                None => exit_now(0),
                Some(pid) => pid,
            };
            let pidfd = pidfd_open(pid).unwrap();
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
            while !pidfd_exited(&pidfd) {
                assert!(std::time::Instant::now() < deadline, "pidfd_exited timed out at iteration {i} for {pid}");
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            assert_eq!(try_wait(pid), Err(libc::ECHILD), "zombie left after pidfd_exited at iteration {i} for {pid}");
        }
    }

    #[test]
    fn set_pdeathsig_kill_keeps_child_alive_while_parent_lives_and_reaps_via_pidfd() {
        use std::io::{Read, Write};
        let (mut rx, mut tx) = io::pipe().unwrap();
        let parent = std::process::id() as libc::pid_t;
        match fork_process().unwrap() {
            None => {
                drop(rx);
                if !set_pdeathsig_kill(parent) {
                    exit_now(41);
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
                let _ = tx.write_all(b"ok");
                drop(tx);
                exit_now(0);
            }
            Some(pid) => {
                drop(tx);
                let pidfd = pidfd_open(pid).unwrap();
                let mut got = Vec::new();
                rx.read_to_end(&mut got).unwrap();
                assert_eq!(got, b"ok");
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
                while !pidfd_exited(&pidfd) {
                    assert!(std::time::Instant::now() < deadline, "pidfd_exited timed out for {pid}");
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn process_holds_macos_detects_open_fd_and_mmap() {
        let dir = std::env::temp_dir().join(format!("leap-sys-holds-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file_path = dir.join("held.bin");
        std::fs::write(&file_path, vec![0x42u8; 16384]).unwrap();
        // Open regular file descriptor in a child process and verify detection + release.
        let mut child = std::process::Command::new("/bin/sh")
            .args(["-c", "exec 3<\"$1\"; echo ready; read _", "sh"])
            .arg(&file_path)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::{BufRead, BufReader};
            let mut line = String::new();
            BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
            assert_eq!(line.trim(), "ready");
        }
        assert!(process_holds_macos(&dir).unwrap(), "must detect open fd under dir");
        {
            use std::io::Write;
            let mut stdin = child.stdin.take().unwrap();
            let _ = stdin.write_all(b"\n");
        }
        assert!(child.wait().unwrap().success());
        assert!(!process_holds_macos(&dir).unwrap(), "must clear after child exits");
        // Verify file-backed mmap detection even after closing the file descriptor.
        {
            let f = std::fs::File::open(&file_path).unwrap();
            let map = crate::mmap::map_immutable(&f).unwrap();
            drop(f);
            assert!(process_holds_macos(&dir).unwrap(), "must detect mapped file after fd close");
            drop(map);
        }
        assert!(!process_holds_macos(&dir).unwrap(), "must clear after unmap");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn inherited_pidfd_drop_in_forked_child_does_not_close_reused_fd() {
        // On macOS, `kqueue` fds are closed by the kernel on `fork()`, so a newly opened fd in the child
        // can reuse the inherited `PidFd`'s numeric descriptor. Dropping the inherited `PidFd` in the
        // child must NOT close that reused descriptor.
        let inherited = pidfd_open(std::process::id() as libc::pid_t).unwrap();
        match fork_process().unwrap() {
            None => {
                let (rx, mut tx) = io::pipe().unwrap();
                drop(inherited);
                use std::io::{Read, Write};
                let ok = tx.write_all(b"x").is_ok() && {
                    let mut b = [0u8; 1];
                    (&rx).read_exact(&mut b).is_ok() && b == [b'x']
                };
                exit_now(if ok { 0 } else { 1 });
            }
            Some(pid) => {
                let st = wait(pid).unwrap();
                assert!(libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0, "{st:#x}");
            }
        }
    }

    #[test]
    fn dgram_scm_rights_roundtrip() {
        use std::io::{Read, Write};
        use std::os::fd::AsFd;
        let (tx_sock, rx_sock) = UnixDatagram::pair().unwrap();
        let (mut pipe_rx, pipe_tx) = io::pipe().unwrap();
        send_dgram_with_fds(&tx_sock, b"spawn-req", &[pipe_tx.as_fd()]).unwrap();
        drop(pipe_tx);
        let mut buf = [0u8; 64];
        let (n, fds) = recv_dgram_with_fds(&rx_sock, &mut buf).unwrap();
        assert_eq!(&buf[..n], b"spawn-req");
        assert_eq!(fds.len(), 1);
        let mut received_tx = io::PipeWriter::from(fds.into_iter().next().unwrap());
        received_tx.write_all(b"ok").unwrap();
        drop(received_tx);
        let mut out = Vec::new();
        pipe_rx.read_to_end(&mut out).unwrap();
        assert_eq!(out, b"ok");
    }
}

#[cfg(test)]
mod fork_thread_tests {
    use super::*;

    #[test]
    fn joined_scoped_threads_finish_before_fork_check() {
        for _ in 0..20 {
            std::thread::scope(|s| {
                let handles: Vec<_> = (0..8)
                    .map(|_| {
                        s.spawn(|| {
                            let buf = vec![0u8; 4096];
                            std::hint::black_box(&buf);
                        })
                    })
                    .collect();
                for h in handles {
                    h.join().unwrap();
                }
            });
            assert_no_extra_threads("test-fork");
        }
    }
}
