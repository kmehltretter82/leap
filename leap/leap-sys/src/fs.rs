//! Temporary files and directories as libuv makes them (`mkostemp`, `mkdtemp`), and directory watches (`inotify` on
//! Linux, `kqueue` on macOS).
use crate::stdio::errno;
use std::ffi::CString;
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`.
#[cfg(target_os = "linux")]
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkostemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let fd = unsafe { libc::mkostemp(buf.as_mut_ptr().cast(), libc::O_CLOEXEC) };
    if fd < 0 { return Err(errno()); }
    let path = CString::from_vec_with_nul(buf).expect("mkostemp preserves NUL termination");
    Ok((fd, path))
}

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`. `libc` 0.2 does not bind `mkostemp` on Apple targets, so create with `mkstemp` and set `FD_CLOEXEC`.
#[cfg(not(target_os = "linux"))]
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkstemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination;
    // `fcntl(F_SETFD, FD_CLOEXEC)` marks the freshly opened descriptor close-on-exec.
    let fd = unsafe {
        let fd = libc::mkstemp(buf.as_mut_ptr().cast());
        if fd >= 0 && libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            let err = errno();
            libc::close(fd);
            return Err(err);
        }
        fd
    };
    if fd < 0 { return Err(errno()); }
    let path = CString::from_vec_with_nul(buf).expect("mkstemp preserves NUL termination");
    Ok((fd, path))
}

/// A new directory from `template` (ending in `XXXXXX`): its path, or `errno`.
pub fn temp_dir(template: CString) -> Result<CString, i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkdtemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let r = unsafe { libc::mkdtemp(buf.as_mut_ptr().cast()) };
    if r.is_null() { return Err(errno()); }
    Ok(CString::from_vec_with_nul(buf).expect("mkdtemp preserves NUL termination"))
}

/// A part of a name that no other process gives, nor this one again, `PID-NUMBER`: for a file or directory that is written beside its
/// place and renamed into it, in a directory that other processes write too. The number is random. The PID alone does not do: processes
/// of two PID namespaces, as two sandboxes over one cache, have the same ones.
pub fn unique_name() -> String {
    use std::hash::{BuildHasher, Hash, Hasher};
    static COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    // Random keys of this process, which a forked child has too: its PID is another, or, of a child after one that ended, its time.
    let mut number = std::hash::RandomState::new().build_hasher();
    std::time::SystemTime::now().hash(&mut number);
    COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed).hash(&mut number);
    format!("{}-{}", std::process::id(), number.finish())
}

/// Create a brand-new owner-only (`0700`) temporary directory under `parent` named `<prefix>-XXXXXX`
/// via `mkdtemp`, failing if it cannot be created.
pub fn create_private_dir(parent: &Path, prefix: &str) -> io::Result<std::path::PathBuf> {
    let template = parent.join(format!("{prefix}-XXXXXX"));
    let template_c = CString::new(template.as_os_str().as_bytes())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    let dir_c = temp_dir(template_c).map_err(io::Error::from_raw_os_error)?;
    Ok(std::path::PathBuf::from(std::ffi::OsStr::from_bytes(dir_c.as_bytes())))
}

/// A directory watch whose descriptor polls readable when entries are created or moved in.
/// On macOS, `kqueue` descriptors are closed by the kernel across `fork()`, so `Drop` only closes the
/// kqueue fd in the creating process (preventing a forked child from closing a newly reused fd number).
pub struct DirWatch {
    fd: Option<File>,
    #[cfg(target_os = "macos")]
    _dir: File,
    #[cfg(target_os = "macos")]
    owner_pid: u32,
}

impl AsRawFd for DirWatch {
    fn as_raw_fd(&self) -> RawFd {
        #[cfg(target_os = "macos")]
        assert_eq!(self.owner_pid, std::process::id(), "DirWatch kqueue fd is not valid after fork");
        self.fd.as_ref().expect("DirWatch live").as_raw_fd()
    }
}

impl Drop for DirWatch {
    fn drop(&mut self) {
        #[cfg(target_os = "macos")]
        if self.owner_pid != std::process::id() {
            std::mem::forget(self.fd.take());
        }
    }
}

impl DirWatch {
    /// Take the events so far, passing `seen` the name of each entry created or moved into the directory; false when
    /// names were dropped or unavailable (inotify queue overflow on Linux, or `EVFILT_VNODE` on macOS), so that only
    /// a scan of the directory sees them all.
    #[cfg(target_os = "linux")]
    pub fn drain(&self, mut seen: impl FnMut(&[u8])) -> bool {
        use std::io::Read;
        let mut buf = [0u8; 4096];
        let mut complete = true;
        let file = self.fd.as_ref().expect("DirWatch live");
        loop {
            let n = match (&*file).read(&mut buf) {
                Ok(n) if n > 0 => n,
                _ => return complete,
            };
            let mut at = 0;
            while at < n {
                // `struct inotify_event`: wd, mask, cookie, len, then `len` bytes of NUL-padded name.
                let mask = u32::from_ne_bytes(buf[at + 4..at + 8].try_into().unwrap());
                let len = u32::from_ne_bytes(buf[at + 12..at + 16].try_into().unwrap()) as usize;
                let name = &buf[at + 16..at + 16 + len];
                if mask & libc::IN_Q_OVERFLOW != 0 { complete = false; }
                seen(&name[..name.iter().position(|&b| b == 0).unwrap_or(len)]);
                at += 16 + len;
            }
        }
    }

    /// Take the pending kqueue events on macOS; `EVFILT_VNODE` does not report created filenames, so return `false`
    /// to tell callers to scan the directory.
    #[cfg(target_os = "macos")]
    pub fn drain(&self, _seen: impl FnMut(&[u8])) -> bool {
        let kq = self.as_raw_fd();
        let mut events = [libc::kevent {
            ident: 0,
            filter: 0,
            flags: 0,
            fflags: 0,
            data: 0,
            udata: std::ptr::null_mut(),
        }; 16];
        let zero = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        loop {
            // SAFETY: `kq` is a live kqueue descriptor owned by this process (checked in `as_raw_fd`);
            // `kevent` writes at most `events.len()` entries with zero timeout.
            let n = unsafe {
                libc::kevent(
                    kq,
                    std::ptr::null(),
                    0,
                    events.as_mut_ptr(),
                    events.len() as libc::c_int,
                    &zero,
                )
            };
            if n <= 0 {
                break;
            }
        }
        false
    }
}

/// Open a non-blocking, close-on-exec directory watch on `dir` for created and moved-in entries.
#[cfg(target_os = "linux")]
pub fn watch_dir_created(dir: &Path) -> io::Result<DirWatch> {
    let path = CString::new(dir.as_os_str().as_bytes())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    // SAFETY: `inotify_init1` returns a fresh owned fd when >= 0; `inotify_add_watch` borrows `path`.
    unsafe {
        let fd = libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC);
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let file = File::from_raw_fd(fd);
        let wd = libc::inotify_add_watch(file.as_raw_fd(), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO);
        if wd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(DirWatch { fd: Some(file) })
    }
}

/// Open a non-blocking, close-on-exec kqueue directory watch on `dir` for `NOTE_WRITE` events.
#[cfg(target_os = "macos")]
pub fn watch_dir_created(dir: &Path) -> io::Result<DirWatch> {
    let path = CString::new(dir.as_os_str().as_bytes())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    // SAFETY: `kqueue` returns a fresh owned fd when >= 0; `fcntl(FD_CLOEXEC)` marks it close-on-exec.
    let fd = unsafe {
        let kq = libc::kqueue();
        if kq < 0 {
            return Err(io::Error::last_os_error());
        }
        let fd = File::from_raw_fd(kq);
        if libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
            return Err(io::Error::last_os_error());
        }
        fd
    };
    // SAFETY: `open` borrows the NUL-terminated `path` and returns a fresh owned fd when >= 0.
    let dir_file = unsafe {
        let dir_fd = libc::open(path.as_ptr(), libc::O_EVTONLY | libc::O_CLOEXEC);
        if dir_fd < 0 {
            return Err(io::Error::last_os_error());
        }
        File::from_raw_fd(dir_fd)
    };
    let ev = libc::kevent {
        ident: dir_file.as_raw_fd() as libc::uintptr_t,
        filter: libc::EVFILT_VNODE,
        flags: libc::EV_ADD | libc::EV_CLEAR,
        fflags: libc::NOTE_WRITE,
        data: 0,
        udata: std::ptr::null_mut(),
    };
    // SAFETY: `fd` is our live kqueue descriptor and `ev` is a single initialized `kevent`.
    let rc = unsafe { libc::kevent(fd.as_raw_fd(), &ev, 1, std::ptr::null_mut(), 0, std::ptr::null()) };
    if rc < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(DirWatch { fd: Some(fd), _dir: dir_file, owner_pid: std::process::id() })
}

/// Atomically rename `from` to `to` only if `to` does not already exist (`renameat2` with `RENAME_NOREPLACE` on Linux,
/// `renamex_np` with `RENAME_EXCL` on macOS).
pub fn rename_if_new(from: &Path, to: &Path) -> Result<(), i32> {
    rustix::fs::renameat_with(rustix::fs::CWD, from, rustix::fs::CWD, to, rustix::fs::RenameFlags::NOREPLACE)
        .map_err(|e| e.raw_os_error())
}

#[cfg(test)]
mod tests {
    use super::{create_private_dir, unique_name};
    use std::os::unix::fs::PermissionsExt;

    /// A name is `PID-NUMBER`, digits alone, and no two are the same, of one process as of two whose PIDs may be the same.
    #[test]
    fn no_two_names_are_the_same() {
        let of_this = |name: &str| name.split_once('-').is_some_and(|(pid, n)| pid == std::process::id().to_string() && n.bytes().all(|b| b.is_ascii_digit()));
        let threads: Vec<_> = (0..4).map(|_| std::thread::spawn(|| (0..1000).map(|_| unique_name()).collect::<Vec<_>>())).collect();
        let names: Vec<String> = threads.into_iter().flat_map(|t| t.join().unwrap()).collect();
        assert!(names.iter().all(|n| of_this(n)));
        let numbers: std::collections::HashSet<&str> = names.iter().map(|n| n.split_once('-').unwrap().1).collect();
        assert_eq!(numbers.len(), names.len());
    }

    #[test]
    fn create_private_dir_is_unique_owner_only_and_rejects_bad_parent() {
        let parent = std::env::temp_dir();
        let d1 = create_private_dir(&parent, "leap-sys-priv-test").expect("create first private dir");
        let d2 = create_private_dir(&parent, "leap-sys-priv-test").expect("create second private dir");
        assert_ne!(d1, d2);
        for d in [&d1, &d2] {
            let meta = std::fs::symlink_metadata(d).unwrap();
            assert!(meta.is_dir());
            assert_eq!(meta.permissions().mode() & 0o777, 0o700);
        }
        let regular_file = d1.join("not-a-dir");
        std::fs::write(&regular_file, b"x").unwrap();
        assert!(create_private_dir(&regular_file, "leap-sys-priv-test").is_err());
        assert!(create_private_dir(&d1.join("missing"), "leap-sys-priv-test").is_err());
        std::fs::remove_dir_all(&d1).unwrap();
        std::fs::remove_dir_all(&d2).unwrap();
    }
}
