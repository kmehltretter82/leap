//! The numbers `/proc` knows processes by.
//!
//! A mounted `/proc` numbers processes in the PID namespace it was mounted in. A sandbox can give its processes a PID
//! namespace of their own and leave them the outer `/proc`: there `/proc/self` is still the process that reads it, but
//! `/proc/N` is not the process that `getpid`, `fork` or `kill` call `N`. So a path below `/proc` takes a number from here
//! or from `/proc` itself (`/proc/N/task/N/children`, `/proc/N/stat`, `/proc/locks`), and a system call takes a PID. On a
//! system other than Linux a process's number is its PID.
use std::io;

#[cfg(target_os = "linux")]
fn unknown(what: impl std::fmt::Display) -> io::Error { io::Error::new(io::ErrorKind::NotFound, format!("{what} in /proc")) }

/// The number of this process.
#[cfg(target_os = "linux")]
pub fn own_number() -> io::Result<u32> {
    std::fs::read_link("/proc/self")?.to_str().and_then(|n| n.parse().ok()).ok_or_else(|| unknown("this process"))
}

/// The number of the process with PID `pid`.
#[cfg(target_os = "linux")]
pub fn number(pid: u32) -> io::Result<u32> {
    if pid == std::process::id() { return own_number(); }
    let pidfd = crate::process::pidfd_open(pid as libc::pid_t)?;
    let info = std::fs::read_to_string(format!("/proc/self/fdinfo/{}", std::os::fd::AsRawFd::as_raw_fd(&pidfd)))?;
    // 0 is a process outside the namespace of `/proc`, and -1 one that was reaped.
    info.lines().find_map(|l| l.strip_prefix("Pid:")?.trim().parse().ok()).filter(|&n| n != 0).ok_or_else(|| unknown(format_args!("process {pid}")))
}

/// The PID, in this process's namespace, of a process of that namespace with number `number`.
#[cfg(target_os = "linux")]
pub fn pid(number: u32) -> io::Result<u32> {
    // A process's PIDs, from the namespace of `/proc` in to its own.
    let pids = |process: &str| -> io::Result<Vec<u32>> {
        let status = std::fs::read_to_string(format!("/proc/{process}/status"))?;
        Ok(status.lines().find_map(|l| l.strip_prefix("NSpid:")).into_iter().flat_map(str::split_whitespace).filter_map(|n| n.parse().ok()).collect())
    };
    let depth = pids("self")?.len();
    pids(&number.to_string())?.get(depth.wrapping_sub(1)).copied().ok_or_else(|| unknown(format_args!("the PID of {number}")))
}

#[cfg(not(target_os = "linux"))]
pub fn own_number() -> io::Result<u32> { Ok(std::process::id()) }

#[cfg(not(target_os = "linux"))]
pub fn number(pid: u32) -> io::Result<u32> { Ok(pid) }

#[cfg(not(target_os = "linux"))]
pub fn pid(number: u32) -> io::Result<u32> { Ok(number) }

#[cfg(all(test, target_os = "linux"))]
mod tests {
    #[test]
    fn numbers_and_pids_name_the_same_processes() {
        let mut child = std::process::Command::new("sleep").arg("60").spawn().unwrap();
        let of_child = super::number(child.id()).unwrap();
        assert_eq!(super::pid(of_child).unwrap(), child.id());
        assert_eq!(super::pid(super::own_number().unwrap()).unwrap(), std::process::id());
        assert_eq!(super::number(std::process::id()).unwrap(), super::own_number().unwrap());
        let stat = std::fs::read_to_string(format!("/proc/{of_child}/stat")).unwrap();
        let parent = stat.rsplit_once(") ").unwrap().1.split(' ').nth(1).unwrap();
        assert_eq!(parent, super::own_number().unwrap().to_string());
        child.kill().unwrap();
        child.wait().unwrap();
        assert!(super::number(child.id()).is_err());
    }
}
