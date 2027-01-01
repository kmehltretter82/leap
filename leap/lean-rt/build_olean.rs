//! Read the release identity from the installed data without running a compiler.
use std::{fs::File, io::Read, path::Path};

pub fn githash(toolchain: &Path, version: &str) -> String {
    let path = toolchain.join("lib/lean/Init.olean");
    println!("cargo:rerun-if-changed={}", path.display());
    // Format 2. See lab/refs/olean.md and lean-rt/src/verified.rs.
    let mut header = [0; 80];
    File::open(&path).and_then(|mut f| f.read_exact(&mut header))
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert!(header.starts_with(b"olean\x02"), "{}: expected .olean format 2", path.display());
    let found = header[7..40].split(|b| *b == 0).next().unwrap();
    assert_eq!(found, version.as_bytes(), "{}: expected Lean {version}", path.display());
    let hash = &header[40..80];
    assert!(hash.iter().all(u8::is_ascii_hexdigit), "{}: invalid Git hash", path.display());
    String::from_utf8(hash.to_vec()).unwrap()
}
