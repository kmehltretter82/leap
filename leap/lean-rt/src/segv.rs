//! Segmentation faults. A fault the kernel raises is reported, each line written by itself: its address and code, the
//! faulting instruction's library and offset, the IR functions running on the faulting thread's runtime, and the native
//! backtrace. A fault in the guard below the stack its thread runs on is a stack overflow: stock Lean's report of one
//! comes first, and the process aborts as stock's does. Any other SIGSEGV, also one sent to the process, then takes its
//! default action, so the process dies by it.
use std::cell::Cell;
use std::ffi::c_void;

/// Bytes of a runtime thread's alternate signal stack, where the handler runs when the thread's own stack is spent; room
/// for the report's backtrace.
const ALT_STACK_BYTES: usize = 1 << 20;

thread_local! {
    /// The guard `[low, high)` below the stack this thread runs on.
    static GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The guard below the thread's own stack, for when its own fiber runs again.
    static THREAD_GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// This thread's runtime and the function naming its running IR functions.
    static FRAMES: Cell<(*const (), Option<fn(*const ()) -> String>)> = const { Cell::new((std::ptr::null(), None)) };
}

/// The IR functions running on this thread's runtime.
pub(crate) fn frames() -> String {
    let (rt, names) = FRAMES.get();
    names.map(|f| f(rt)).unwrap_or_default()
}

/// This thread runs on a fiber's stack whose guard is `guard` from now on, or (`None`) on its own.
pub(crate) fn run_on(guard: Option<(usize, usize)>) {
    GUARD.set(guard.unwrap_or_else(|| THREAD_GUARD.get()));
}

/// Report the faults of this thread as the module says, naming the frames `names(rt)` lists. The handler is the
/// process's; the alternate stack, the thread's own stack guard and the runtime are this thread's.
pub(crate) fn install(rt: *const (), names: fn(*const ()) -> String) {
    static HANDLER: std::sync::Once = std::sync::Once::new();
    HANDLER.call_once(|| {
        let _action = unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = handler as usize;
            action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            libc::sigemptyset(&mut action.sa_mask);
            assert_eq!(libc::sigaction(libc::SIGSEGV, &action, std::ptr::null_mut()), 0, "installing the SIGSEGV handler");
            action
        };
        #[cfg(target_os = "macos")]
        // SAFETY: on Apple silicon, faulting on a `PROT_NONE` stack guard page raises `SIGBUS`.
        unsafe {
            assert_eq!(libc::sigaction(libc::SIGBUS, &_action, std::ptr::null_mut()), 0, "installing the SIGBUS handler");
        }
    });
    if FRAMES.get().1.is_none() {
        unsafe {
            let alt = libc::mmap(std::ptr::null_mut(), ALT_STACK_BYTES, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0);
            assert!(alt != libc::MAP_FAILED, "reserving the alternate signal stack");
            let stack = libc::stack_t { ss_sp: alt, ss_flags: 0, ss_size: ALT_STACK_BYTES };
            assert_eq!(libc::sigaltstack(&stack, std::ptr::null_mut()), 0, "installing the alternate signal stack");
        }
        THREAD_GUARD.set(thread_guard());
        GUARD.set(THREAD_GUARD.get());
    }
    FRAMES.set((rt, Some(names)));
}

/// The guard below the calling thread's own stack: the pages below its lowest address and above it, as far as the
/// thread's guard size reaches (at least a page), since whether the guard is inside the reported stack varies.
#[cfg(not(target_os = "macos"))]
fn thread_guard() -> (usize, usize) {
    unsafe {
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        assert_eq!(libc::pthread_getattr_np(libc::pthread_self(), &mut attr), 0, "the thread's stack");
        let (mut low, mut size, mut guard) = (std::ptr::null_mut::<c_void>(), 0usize, 0usize);
        libc::pthread_attr_getstack(&attr, &mut low, &mut size);
        libc::pthread_attr_getguardsize(&attr, &mut guard);
        libc::pthread_attr_destroy(&mut attr);
        let guard = guard.max(libc::sysconf(libc::_SC_PAGESIZE) as usize);
        (low as usize - guard, low as usize + guard)
    }
}

/// The guard below the calling thread's own stack on macOS, using `pthread_get_stackaddr_np` / `pthread_get_stacksize_np`.
#[cfg(target_os = "macos")]
fn thread_guard() -> (usize, usize) {
    // SAFETY: `pthread_self()` returns the calling thread handle; the Darwin stack query functions and `sysconf` read
    // thread/kernel metadata without taking mutable pointers.
    let (low, guard) = unsafe {
        let me = libc::pthread_self();
        let top = libc::pthread_get_stackaddr_np(me) as usize;
        let size = libc::pthread_get_stacksize_np(me);
        (top.saturating_sub(size), libc::sysconf(libc::_SC_PAGESIZE) as usize)
    };
    (low - guard, low + guard)
}

/// A line of the report, formatted on the stack: the fault may have happened inside the allocator.
struct Line {
    bytes: [u8; 1024],
    len: usize,
}

impl Line {
    fn new() -> Self {
        Self { bytes: [0; 1024], len: 0 }
    }
    fn push(&mut self, s: &[u8]) {
        let n = s.len().min(self.bytes.len() - self.len);
        self.bytes[self.len..self.len + n].copy_from_slice(&s[..n]);
        self.len += n;
    }
    fn write(mut self) {
        self.push(b"\n");
        write_stderr(&self.bytes[..self.len]);
    }
}

impl std::fmt::Write for Line {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.push(s.as_bytes());
        Ok(())
    }
}

/// A stack overflow outside a guard page (the interpreter's own stack running out): stock Lean's report, then abort.
pub(crate) fn stack_overflow() -> ! {
    write_stderr(b"\nStack overflow detected. Aborting.\n");
    std::process::abort()
}

fn write_stderr(bytes: &[u8]) {
    unsafe { libc::write(libc::STDERR_FILENO, bytes.as_ptr() as *const c_void, bytes.len()) };
}

// `libc` 0.2 does not define `ucontext_t` or `__darwin_mcontext64` on Apple targets; match
// Darwin's `<sys/_types/_ucontext.h>` and `<mach/arm/_structs.h>` layouts and assert the offsets.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[repr(C)]
struct DarwinMContext64 {
    es_far: u64,
    es_esr: u32,
    es_exception: u32,
    ss_x: [u64; 29],
    ss_fp: u64,
    ss_lr: u64,
    ss_sp: u64,
    ss_pc: u64,
    ss_cpsr: u32,
    ss_pad: u32,
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[repr(C)]
struct DarwinUContext {
    uc_onstack: libc::c_int,
    uc_sigmask: libc::sigset_t,
    uc_stack: libc::stack_t,
    uc_link: *mut c_void,
    uc_mcsize: usize,
    uc_mcontext: *const DarwinMContext64,
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
const _: () = {
    assert!(std::mem::offset_of!(DarwinUContext, uc_mcontext) == 48);
    assert!(std::mem::offset_of!(DarwinMContext64, es_far) == 0);
    assert!(std::mem::offset_of!(DarwinMContext64, es_esr) == 8);
    assert!(std::mem::offset_of!(DarwinMContext64, ss_pc) == 272);
};

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn is_kernel_fault(code: libc::c_int, addr: usize, context: *mut c_void) -> bool {
    if code <= 0 {
        return false;
    }
    // XNU's arm64 `sendsig` (`bsd/dev/arm/unix_signal.c`) ignores the signal subcode, hardcodes
    // `si_code = SEGV_ACCERR` (2), leaves `si_pid = 0`, and copies `si_addr` from `mctx->es.far`
    // (the thread's last synchronous EL1 exception, per `osfmk/arm64/status.c`). Checking `es_esr`
    // filters out sent signals delivered from a syscall (`EC == 0x15`), though an asynchronous
    // `kill(..., SIGSEGV)` delivered right after a resolved VM page fault still carries that fault's
    // `EC == 0x24` and `es_far` — a limit of POSIX `SA_SIGINFO` on macOS.
    // SAFETY: the kernel passes a valid `ucontext_t` (`DarwinUContext`) to an `SA_SIGINFO` handler.
    let (far, esr) = unsafe {
        let mctx = (*(context as *const DarwinUContext)).uc_mcontext;
        if mctx.is_null() {
            return false;
        }
        ((*mctx).es_far as usize, (*mctx).es_esr)
    };
    matches!(esr >> 26, 0x20 | 0x22 | 0x24 | 0x26) && far == addr
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn fault_ip(context: *mut c_void) -> usize {
    // SAFETY: the kernel passes a valid `ucontext_t` (`DarwinUContext`) to an `SA_SIGINFO` handler.
    unsafe {
        let mctx = (*(context as *const DarwinUContext)).uc_mcontext;
        if mctx.is_null() { 0 } else { (*mctx).ss_pc as usize }
    }
}

extern "C" fn handler(sig: libc::c_int, info: *mut libc::siginfo_t, context: *mut c_void) {
    use std::fmt::Write as _;
    let (code, addr) = unsafe { ((*info).si_code, (*info).si_addr() as usize) };
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    let kernel_fault = is_kernel_fault(code, addr, context);
    #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
    let kernel_fault = code > 0;
    // A positive code is a fault the kernel raised; a signal another process sent has none.
    if kernel_fault {
        let (low, high) = GUARD.get();
        let overflow = low <= addr && addr < high;
        if overflow { write_stderr(b"\nStack overflow detected. Aborting.\n"); }
        let mut line = Line::new();
        let _ = write!(line, "[segv] fault at {addr:#x} (si_code {code})");
        line.write();
        #[cfg(target_os = "linux")]
        let ip = {
            let registers = unsafe { &(*(context as *const libc::ucontext_t)).uc_mcontext };
            #[cfg(target_arch = "x86_64")]
            { registers.gregs[libc::REG_RIP as usize] as usize }
            #[cfg(target_arch = "aarch64")]
            { registers.pc as usize }
        };
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        let ip = fault_ip(context);
        let mut found: libc::Dl_info = unsafe { std::mem::zeroed() };
        let mut line = Line::new();
        let _ = write!(line, "[segv] ip {ip:#x} = ");
        if unsafe { libc::dladdr(ip as *const c_void, &mut found) } != 0 && !found.dli_fname.is_null() {
            line.push(unsafe { std::ffi::CStr::from_ptr(found.dli_fname) }.to_bytes());
            let _ = write!(line, " + {:#x}", ip - found.dli_fbase as usize);
        } else {
            line.push(b"?");
        }
        line.write();
        write_stderr(format!("[segv] Lean frames: {}\n", frames()).as_bytes());
        write_stderr(format!("[segv] backtrace:\n{}\n", std::backtrace::Backtrace::force_capture()).as_bytes());
        if overflow { unsafe { libc::abort() }; }
    }
    unsafe {
        libc::signal(sig, libc::SIG_DFL);
        libc::raise(sig);
    }
}
