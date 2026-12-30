//! `print!` and its like in place of the standard library's, which panic when the output can't be written, as on a full disk.
//! What goes to standard error is a notice, or a line of a build's log, which leap does without. Output that a user asked for
//! ends the command with an error.
#![forbid(unsafe_code)]

macro_rules! eprint {
    ($($arg:tt)*) => {{ use std::io::Write as _; let _ = write!(std::io::stderr().lock(), $($arg)*); }};
}
macro_rules! eprintln {
    () => {{ use std::io::Write as _; let _ = writeln!(std::io::stderr().lock()); }};
    ($($arg:tt)*) => {{ use std::io::Write as _; let _ = writeln!(std::io::stderr().lock(), $($arg)*); }};
}
macro_rules! print {
    ($($arg:tt)*) => {{ use std::io::Write as _; crate::prints::Printed::printed(write!(std::io::stdout().lock(), $($arg)*)); }};
}
macro_rules! println {
    () => {{ use std::io::Write as _; crate::prints::Printed::printed(writeln!(std::io::stdout().lock())); }};
    ($($arg:tt)*) => {{ use std::io::Write as _; crate::prints::Printed::printed(writeln!(std::io::stdout().lock(), $($arg)*)); }};
}

/// The result of writing output that a user asked for.
pub(crate) trait Printed {
    /// End the command with an error if the output could not be written. A build's own standard output is its log, which it does
    /// without.
    fn printed(self);
}

impl Printed for std::io::Result<()> {
    fn printed(self) {
        if let Err(error) = self && !crate::build::output::writes_a_log() {
            crate::cli::fail_output(error);
        }
    }
}
