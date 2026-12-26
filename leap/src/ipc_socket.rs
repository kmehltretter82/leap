#![forbid(unsafe_code)]
//! Local Unix-domain IPC sockets: abstract namespace sockets on Linux, and path-backed sockets inside a verified
//! `0700` per-user directory (`confstr(_CS_DARWIN_USER_TEMP_DIR)/leap-s`) on macOS.
use std::io;
use std::ops::Deref;
use std::os::unix::net::{SocketAddr, UnixDatagram, UnixListener, UnixStream};

#[cfg(not(target_os = "linux"))]
fn socket_dir() -> io::Result<std::path::PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
    let base = leap_sys::process::user_temp_dir()?;
    let dir = base.join("leap-s");
    match std::fs::DirBuilder::new().mode(0o700).create(&dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e),
    }
    // Verify the directory through an opened descriptor (`O_DIRECTORY | O_NOFOLLOW`), never chmod-ing a directory
    // we did not create.
    let fd = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(&dir)?;
    let meta = fd.metadata()?;
    if !meta.is_dir() || meta.uid() != leap_sys::process::effective_uid() || (meta.mode() & 0o777) != 0o700 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!("socket directory {} does not have owner-only 0700 permissions", dir.display()),
        ));
    }
    Ok(dir)
}

#[cfg(not(target_os = "linux"))]
fn socket_path(name: &str) -> io::Result<std::path::PathBuf> {
    let dir = socket_dir()?;
    let hash = blake3::hash(name.as_bytes()).to_hex();
    Ok(dir.join(format!("{}.s", &hash[..24])))
}

/// Remove stale `.s` entries left behind in `dir` by workers that exited via `_exit`, skipping `skip` and never
/// removing any socket that still accepts stream or datagram connections.
#[cfg(not(target_os = "linux"))]
fn sweep_stale_sockets(dir: &std::path::Path, skip: &std::path::Path) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut probe: Option<UnixDatagram> = None;
    for entry in entries.flatten() {
        let path = entry.path();
        if path == skip || path.extension().and_then(|e| e.to_str()) != Some("s") {
            continue;
        }
        let stale = match UnixStream::connect(&path) {
            Ok(_) => false,
            Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => true,
            Err(e) if e.raw_os_error() == Some(libc::EPROTOTYPE) => {
                // Datagram socket: check whether a receiver is bound.
                let sock = match probe.as_ref() {
                    Some(s) => Some(s),
                    None => {
                        probe = UnixDatagram::unbound().ok();
                        probe.as_ref()
                    }
                };
                sock.is_some_and(|s| matches!(s.connect(&path), Err(de) if de.kind() == io::ErrorKind::ConnectionRefused))
            }
            Err(_) => false,
        };
        if stale {
            let _ = std::fs::remove_file(&path);
        }
    }
}

/// The socket address for logical IPC name `name`.
pub(crate) fn address(name: &str) -> io::Result<SocketAddr> {
    #[cfg(target_os = "linux")]
    {
        use std::os::linux::net::SocketAddrExt;
        SocketAddr::from_abstract_name(name)
    }
    #[cfg(not(target_os = "linux"))]
    {
        SocketAddr::from_pathname(socket_path(name)?)
    }
}

/// Connect a Unix stream socket to logical IPC name `name`.
pub(crate) fn connect_stream(name: &str) -> io::Result<UnixStream> {
    UnixStream::connect_addr(&address(name)?)
}

/// Send a single non-blocking datagram to logical IPC name `name`.
pub(crate) fn send_dgram(name: &str, bytes: &[u8]) -> io::Result<usize> {
    let socket = UnixDatagram::unbound()?;
    socket.set_nonblocking(true)?;
    socket.send_to_addr(bytes, &address(name)?)
}

/// A bound Unix stream listener that cleans up its path on drop on path-backed platforms (only in the owning PID, so
/// forked children dropping inherited descriptors never unlink the parent's socket).
pub(crate) struct OwnedListener {
    inner: UnixListener,
    #[cfg(not(target_os = "linux"))]
    path: std::path::PathBuf,
    #[cfg(not(target_os = "linux"))]
    owner_pid: u32,
}

impl OwnedListener {
    pub(crate) fn bind(name: &str) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            Ok(Self { inner: UnixListener::bind_addr(&address(name)?)? })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let dir = socket_dir()?;
            let hash = blake3::hash(name.as_bytes()).to_hex();
            let path = dir.join(format!("{}.s", &hash[..24]));
            sweep_stale_sockets(&dir, &path);
            match UnixListener::bind(&path) {
                Ok(inner) => Ok(Self { inner, path, owner_pid: std::process::id() }),
                Err(e) if matches!(e.kind(), io::ErrorKind::AddrInUse | io::ErrorKind::AlreadyExists) => {
                    // Only unlink a stale path after confirming a connect is refused, never removing a live socket.
                    match UnixStream::connect(&path) {
                        Ok(_) => Err(io::Error::new(io::ErrorKind::AddrInUse, format!("{name} already bound"))),
                        Err(ce) if ce.kind() == io::ErrorKind::ConnectionRefused => {
                            let _ = std::fs::remove_file(&path);
                            let inner = UnixListener::bind(&path)?;
                            Ok(Self { inner, path, owner_pid: std::process::id() })
                        }
                        Err(_) => Err(e),
                    }
                }
                Err(e) => Err(e),
            }
        }
    }
}

impl Deref for OwnedListener {
    type Target = UnixListener;
    fn deref(&self) -> &UnixListener {
        &self.inner
    }
}

#[cfg(not(target_os = "linux"))]
impl Drop for OwnedListener {
    fn drop(&mut self) {
        if self.owner_pid == std::process::id() {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

/// A bound Unix datagram socket whose sender identity is guaranteed to be the same effective user:
/// `SO_PASSCRED` + `SCM_CREDENTIALS` on Linux, and binding exclusively inside the verified `0700` per-user socket
/// directory on macOS. Cleans up its path on drop on path-backed platforms (only in the owning PID).
pub(crate) struct OwnedDatagram {
    inner: UnixDatagram,
    #[cfg(not(target_os = "linux"))]
    path: std::path::PathBuf,
    #[cfg(not(target_os = "linux"))]
    owner_pid: u32,
}

impl OwnedDatagram {
    pub(crate) fn bind(name: &str) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            let inner = UnixDatagram::bind_addr(&address(name)?)?;
            leap_sys::process::enable_dgram_passcred(&inner)?;
            Ok(Self { inner })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let dir = socket_dir()?;
            let hash = blake3::hash(name.as_bytes()).to_hex();
            let path = dir.join(format!("{}.s", &hash[..24]));
            sweep_stale_sockets(&dir, &path);
            let inner = match UnixDatagram::bind(&path) {
                Ok(inner) => inner,
                Err(e) if matches!(e.kind(), io::ErrorKind::AddrInUse | io::ErrorKind::AlreadyExists) => {
                    // Datagram sockets have no accept queue; `connect` checks whether a receiver is bound.
                    let probe = UnixDatagram::unbound()?;
                    match probe.connect(&path) {
                        Ok(()) => return Err(io::Error::new(io::ErrorKind::AddrInUse, format!("{name} already bound"))),
                        Err(ce) if ce.kind() == io::ErrorKind::ConnectionRefused => {
                            let _ = std::fs::remove_file(&path);
                            UnixDatagram::bind(&path)?
                        }
                        Err(_) => return Err(e),
                    }
                }
                Err(e) => return Err(e),
            };
            Ok(Self { inner, path, owner_pid: std::process::id() })
        }
    }

    /// Receive one datagram into `buf`, verifying same-UID origin (`SCM_CREDENTIALS` on Linux; the verified `0700`
    /// directory on macOS) and rejecting truncated messages.
    pub(crate) fn recv_same_uid(&self, buf: &mut [u8]) -> io::Result<Option<usize>> {
        #[cfg(target_os = "linux")]
        {
            leap_sys::process::recv_same_uid_dgram(&self.inner, buf)
        }
        #[cfg(not(target_os = "linux"))]
        {
            leap_sys::process::recv_untruncated_dgram(&self.inner, buf)
        }
    }
}

impl Deref for OwnedDatagram {
    type Target = UnixDatagram;
    fn deref(&self) -> &UnixDatagram {
        &self.inner
    }
}

#[cfg(not(target_os = "linux"))]
impl Drop for OwnedDatagram {
    fn drop(&mut self) {
        if self.owner_pid == std::process::id() {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}
