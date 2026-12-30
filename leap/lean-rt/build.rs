//! Links libuv 1.48 as stock Lean links it: the static library of the pinned toolchain, copied alone into the build's
//! output directory so that the toolchain's other libraries stay off the search path.
use std::path::PathBuf;

fn elan_home() -> PathBuf {
    println!("cargo:rerun-if-env-changed=ELAN_HOME");
    std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var("HOME").unwrap()).join(".elan"))
}

fn main() {
    let elan = lean_version(std::path::Path::new("../lean-meta/lean-toolchain"));
    let tc = elan_home().join("toolchains").join(elan);
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());

    let uv = tc.join("lib/libuv.a");
    let uv_out = out.join("libuv.a");
    let _ = std::fs::remove_file(&uv_out);
    std::fs::copy(&uv, &uv_out).unwrap_or_else(|e| panic!("{}: {e}", uv.display()));

    // Link stock Lean's CaDiCaL C++ binding (`cadical.cpp.o` from `libleanrt.a`) and `libcadical.a`
    // against leap's C ABI (`capi.rs`), keeping `cadical.cpp.o` whole so `dlsym` resolves every `lean_cadical_*`.
    let leanrt = tc.join("lib/lean/libleanrt.a");
    let cadical_o = out.join("cadical.cpp.o");
    let st = std::process::Command::new("ar").args(["x", leanrt.to_str().unwrap(), "cadical.cpp.o"]).current_dir(&out).status()
        .unwrap_or_else(|e| panic!("ar x cadical.cpp.o: {e}"));
    assert!(st.success() && cadical_o.is_file(), "extracting cadical.cpp.o from {}", leanrt.display());
    let glue_a = out.join("libcadical_glue.a");
    let _ = std::fs::remove_file(&glue_a);
    let st = std::process::Command::new("ar").args(["rcs", glue_a.to_str().unwrap(), "cadical.cpp.o"]).current_dir(&out).status()
        .unwrap_or_else(|e| panic!("ar rcs libcadical_glue.a: {e}"));
    assert!(st.success(), "archiving libcadical_glue.a");

    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap();
    let target_arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let macos = target_os == "macos";

    let mut static_libs = vec![("lib/lean/libcadical.a", "libcadical.a")];
    if !macos {
        static_libs.push(("lib/libc++.a", "libc++.a"));
        static_libs.push(("lib/libc++abi.a", "libc++abi.a"));
    }
    for (src_rel, dst_name) in static_libs {
        let src = tc.join(src_rel);
        let dst = out.join(dst_name);
        let _ = std::fs::remove_file(&dst);
        std::fs::copy(&src, &dst).unwrap_or_else(|e| panic!("{}: {e}", src.display()));
        println!("cargo:rerun-if-changed={}", src.display());
    }

    println!("cargo:rustc-link-search=native={}", out.display());
    // rust-lld, which links on x86-64, takes a symbol from an archive wherever the archive is. GNU ld, which links on
    // Linux aarch64, only from one after its use: there libuv, which leap-sys uses too, whose archive comes after
    // lean-rt's, is linked whole, and the archives CaDiCaL's glue uses stay out of lean-rt's own, which comes before
    // the glue, and follow the glue in this order. On macOS, Apple ld64 links system libc++ dynamically.
    let gnu_ld = target_arch == "aarch64" && target_os == "linux";
    println!("cargo:rustc-link-lib=static{}=uv", if gnu_ld { ":+whole-archive" } else { "" });
    println!("cargo:rustc-link-lib=static:+whole-archive=cadical_glue");
    let unbundled = if gnu_ld { ":-bundle" } else { "" };
    println!("cargo:rustc-link-lib=static{unbundled}=cadical");
    if macos {
        println!("cargo:rustc-link-lib=dylib=c++");
    } else {
        println!("cargo:rustc-link-lib=static{unbundled}=c++");
        println!("cargo:rustc-link-lib=static{unbundled}=c++abi");
    }
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", uv.display());
    println!("cargo:rerun-if-changed={}", leanrt.display());
    prepared_src_hash();
}

/// Compile-time BLAKE3 digest of the interpreter preparation sources so [`prepared::open_prepared`]
/// does not embed or re-hash ~1.5 MiB of Rust source strings on every process start.
fn prepared_src_hash() {
    let mut h = blake3::Hasher::new();
    for file in ["src/prog.rs", "src/inline.rs", "src/ir.rs", "src/interp.rs", "src/prepared.rs", "src/view.rs", "src/views.rs"] {
        println!("cargo:rerun-if-changed={file}");
        let bytes = std::fs::read(file).unwrap_or_else(|e| panic!("{file}: {e}"));
        h.update(&bytes);
    }
    println!("cargo:rustc-env=LEAP_PREPARED_SRC_HASH={}", h.finalize().to_hex());
}

/// Parse `LEAN_VERSION_STRING`, `LEAN_VERSION_IS_RELEASE` (`0` or `1`) and `LEAN_SPECIAL_VERSION_DESC` (`"..."`)
/// from stock Lean's `include/lean/version.h`.
fn parse_version_h(path: &std::path::Path) -> (String, bool, String) {
    println!("cargo:rerun-if-changed={}", path.display());
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut version_string: Option<String> = None;
    let mut is_release: Option<bool> = None;
    let mut special_desc: Option<String> = None;
    for raw in text.lines() {
        let line = raw.trim();
        if let Some(rest) = line.strip_prefix("#define LEAN_VERSION_STRING ") {
            let trimmed = rest.trim();
            let unquoted = trimmed
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or_else(|| panic!("{}: unexpected LEAN_VERSION_STRING value {trimmed:?}", path.display()));
            version_string = Some(unquoted.to_owned());
        } else if let Some(rest) = line.strip_prefix("#define LEAN_VERSION_IS_RELEASE ") {
            is_release = Some(match rest.trim() {
                "1" => true,
                "0" => false,
                other => panic!("{}: unexpected LEAN_VERSION_IS_RELEASE value {other:?}", path.display()),
            });
        } else if let Some(rest) = line.strip_prefix("#define LEAN_SPECIAL_VERSION_DESC ") {
            let trimmed = rest.trim();
            let unquoted = trimmed
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or_else(|| panic!("{}: unexpected LEAN_SPECIAL_VERSION_DESC value {trimmed:?}", path.display()));
            special_desc = Some(unquoted.to_owned());
        }
    }
    (
        version_string.unwrap_or_else(|| panic!("{}: missing #define LEAN_VERSION_STRING", path.display())),
        is_release.unwrap_or_else(|| panic!("{}: missing #define LEAN_VERSION_IS_RELEASE", path.display())),
        special_desc.unwrap_or_else(|| panic!("{}: missing #define LEAN_SPECIAL_VERSION_DESC", path.display())),
    )
}

/// The Lean version leap targets, from its one source, `leap/lean-meta/lean-toolchain` (`leanprover/lean4:vX.Y.Z[-special]`
/// or `leanprover/lean4-nightly:nightly-YYYY-MM-DD`), as the crate's environment: LEAN_TOOLCHAIN, LEAN_VERSION
/// (X.Y.Z[-special]), LEAN_VERSION_MAJOR, _MINOR, _PATCH, LEAN_VERSION_IS_RELEASE, LEAN_VERSION_SPECIAL_DESC,
/// LEAN_ELAN (elan's directory of the toolchain) and LEAN_GITHASH (the toolchain's `lean --githash`), plus the patch
/// table generated from `leap/lean-meta/lean-patches.tsv` into `$OUT_DIR/lean_patches.rs`. Returns LEAN_ELAN.
fn lean_version(file: &std::path::Path) -> String {
    println!("cargo:rerun-if-changed={}", file.display());
    let toolchain = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display())).trim().to_string();
    let elan = toolchain.replace('/', "--").replace(':', "---");
    let elan_home = elan_home();
    let tc_dir = elan_home.join("toolchains").join(&elan);
    let (hdr_version, base_is_release, base_special) = parse_version_h(&tc_dir.join("include/lean/version.h"));
    let version = if let Some(v) = toolchain.strip_prefix("leanprover/lean4:v") {
        v.to_string()
    } else if let Some(nightly) = toolchain.strip_prefix("leanprover/lean4-nightly:") {
        assert_eq!(base_special, nightly, "{}: LEAN_SPECIAL_VERSION_DESC ({base_special:?}) does not match lean-toolchain nightly ({nightly:?})", tc_dir.display());
        hdr_version
    } else {
        panic!("{}: not leanprover/lean4:vX.Y.Z or leanprover/lean4-nightly:...", file.display());
    };
    let (numeric, special) = version.split_once('-').unwrap_or((&version, ""));
    let parts: Vec<&str> = numeric.split('.').collect();
    assert!(parts.len() == 3 && parts.iter().all(|p| p.parse::<u64>().is_ok()), "{}: not a Lean version X.Y.Z[-special]: {version}", file.display());
    let lean = tc_dir.join("bin/lean");
    let githash = std::process::Command::new(&lean).arg("--githash").output().unwrap_or_else(|e| panic!("{}: {e}", lean.display()));
    assert!(githash.status.success(), "{} --githash failed", lean.display());
    let githash = String::from_utf8(githash.stdout).unwrap().trim().to_string();
    println!("cargo:rerun-if-changed={}", lean.display());
    assert_eq!(base_special, special, "{}: LEAN_SPECIAL_VERSION_DESC ({base_special:?}) does not match lean-toolchain suffix ({special:?})", tc_dir.display());
    let is_release_str = if base_is_release { "true" } else { "false" };
    for (name, value) in [
        ("LEAN_TOOLCHAIN", toolchain.as_str()),
        ("LEAN_VERSION", version.as_str()),
        ("LEAN_VERSION_MAJOR", parts[0]),
        ("LEAN_VERSION_MINOR", parts[1]),
        ("LEAN_VERSION_PATCH", parts[2]),
        ("LEAN_VERSION_IS_RELEASE", is_release_str),
        ("LEAN_VERSION_SPECIAL_DESC", special),
        ("LEAN_ELAN", elan.as_str()),
        ("LEAN_GITHASH", githash.as_str()),
    ] {
        println!("cargo:rustc-env={name}={value}");
    }
    lean_patches(file.parent().unwrap().join("lean-patches.tsv").as_path(), &elan_home, &version, parts[0], parts[1], &githash, base_is_release);
    elan
}

fn lean_patches(file: &std::path::Path, elan_home: &std::path::Path, base_version: &str, major: &str, minor: &str, base_githash: &str, base_is_release: bool) {
    println!("cargo:rerun-if-changed={}", file.display());
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let mut rows: Vec<(String, u64, bool, String, String, u64)> = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 3, "{}:{}: expected 3 tab-separated columns (version, githash, openssl_version)", file.display(), idx + 1);
        let (ver, gh, ssl) = (cols[0], cols[1], cols[2]);
        assert!(ver.len() < 33, "{}:{}: Lean version too long for .olean header: {ver}", file.display(), idx + 1);
        let (vnumeric, vspecial) = ver.split_once('-').unwrap_or((ver, ""));
        let vparts: Vec<&str> = vnumeric.split('.').collect();
        assert!(vparts.len() == 3 && vparts[0] == major && vparts[1] == minor,
            "{}:{}: patch version {ver} is not on line {major}.{minor}", file.display(), idx + 1);
        let patch: u64 = vparts[2].parse().unwrap_or_else(|e| panic!("{}:{}: invalid patch number in {ver}: {e}", file.display(), idx + 1));
        assert!(gh.len() == 40 && gh.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            "{}:{}: invalid 40-char hex githash {gh}", file.display(), idx + 1);
        let ssl_hex = ssl.strip_prefix("0x").unwrap_or_else(|| panic!("{}:{}: openssl_version must start with 0x: {ssl}", file.display(), idx + 1));
        let openssl = u64::from_str_radix(ssl_hex, 16)
            .unwrap_or_else(|e| panic!("{}:{}: invalid openssl_version {ssl}: {e}", file.display(), idx + 1));
        if let Some((prev_ver, prev_patch, _, prev_special, _, _)) = rows.last() {
            let strictly_newer = patch > *prev_patch
                || (patch == *prev_patch && !prev_special.is_empty() && (vspecial.is_empty() || vspecial > prev_special.as_str()));
            assert!(strictly_newer, "{}:{}: patch {ver} must be strictly newer than {prev_ver}", file.display(), idx + 1);
        }
        // Every tagged `leanprover/lean4:vX.Y.Z` release and `vX.Y.Z-rcN` release candidate sets
        // `LEAN_VERSION_IS_RELEASE = 1`; nightlies set `0`. Verify against the installed stock `version.h` whenever present.
        let derived_is_release = !vspecial.starts_with("nightly");
        let version_h = if vspecial.starts_with("nightly") {
            elan_home.join("toolchains").join(format!("leanprover--lean4-nightly---{vspecial}")).join("include/lean/version.h")
        } else {
            elan_home.join("toolchains").join(format!("leanprover--lean4---v{ver}")).join("include/lean/version.h")
        };
        let is_release = if version_h.is_file() {
            let (_, hdr_rel, hdr_special) = parse_version_h(&version_h);
            assert_eq!(hdr_special, vspecial, "{}: LEAN_SPECIAL_VERSION_DESC ({hdr_special:?}) != {vspecial:?}", version_h.display());
            assert_eq!(hdr_rel, derived_is_release, "{}: LEAN_VERSION_IS_RELEASE ({hdr_rel}) != derived ({derived_is_release}) for {ver}", version_h.display());
            hdr_rel
        } else {
            derived_is_release
        };
        rows.push((ver.to_owned(), patch, is_release, vspecial.to_owned(), gh.to_owned(), openssl));
    }
    assert!(!rows.is_empty(), "{}: no patch rows listed", file.display());
    assert_eq!(rows[0].0, base_version, "{}: first row ({}) must match lean-toolchain ({base_version})", file.display(), rows[0].0);
    assert_eq!(rows[0].2, base_is_release, "{}: first row is_release ({}) must match base version.h ({base_is_release})", file.display(), rows[0].2);
    assert_eq!(rows[0].4, base_githash, "{}: base row githash ({}) does not match installed lean --githash ({base_githash})", file.display(), rows[0].4);

    let mut code = String::from("pub const PATCHES: &[LeanPatch] = &[\n");
    for (ver, patch, is_release, special_desc, gh, openssl) in &rows {
        code.push_str(&format!(
            "    LeanPatch {{ version: {ver:?}, patch: {patch}, is_release: {is_release}, special_desc: {special_desc:?}, githash: {gh:?}, openssl_version: {openssl:#x} }},\n"
        ));
    }
    code.push_str("];\n");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("lean_patches.rs");
    std::fs::write(&out, code).unwrap_or_else(|e| panic!("{}: {e}", out.display()));
}
