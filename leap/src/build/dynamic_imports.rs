//! On-demand resolution of modules on `Lean.searchPathRef` / `LEAN_PATH` for `Lean.importModules`
//! in running Lean programs (launcher executables and `lean --run`).
#![forbid(unsafe_code)]

use crate::artifact::{Hash, Section, hex};
use crate::build::{cache, checkpoint, deps::DependencySet, driver, lean_path, lsp_env, output, par, plan_cache};
use crate::modules::OLeanLevel;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const IMPORT_SET_CACHE_VERSION: &[u8] = b"leap-import-set-v1";
/// Build and persist a dependency kernel image when resolving at least this many non-toolchain modules
/// so subsequent `importModules` calls load the kernel image directly instead of replaying sections.
pub(crate) const MIN_KERNEL_IMAGE_MODULES: usize = 64;

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct ResolveRequest {
    pub search_path: Vec<String>,
    pub modules: Vec<String>,
    pub level: u8,
    pub toolchain_dir: PathBuf,
    pub lean_version: String,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct ResolvedModule {
    pub name: String,
    pub artifact_path: PathBuf,
    pub hash: Hash,
    pub from_user_cache: bool,
    pub is_module: bool,
    pub direct_imports: Vec<(String, bool, bool, bool)>,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct ResolvedKernelImage {
    pub cache_root: PathBuf,
    pub cache_key: String,
    pub image_path: PathBuf,
    pub sections: Vec<(u32, Hash)>,
    pub module_slots: Vec<(String, u32)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct ResolveResponse {
    pub ok: bool,
    pub error: Option<String>,
    pub modules: Vec<ResolvedModule>,
    pub kernel_image: Option<ResolvedKernelImage>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct StampCacheEntry {
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    modules: Vec<ResolvedModule>,
    set_key: Option<Hash>,
}

/// Spawn an isolated helper `leap-elab --resolve-import-set` process so workspace resolution and
/// stock `.olean` conversion never mutate the running program's `lean-rt` thread-local state, and
/// capture its stdout/stderr so nothing interferes with the program's own streams (such as REPL JSON).
pub(crate) fn resolve_via_helper(
    search_path: &[String],
    modules: &[String],
    level: OLeanLevel,
) -> Result<ResolveResponse, String> {
    let toolchain_dir = crate::cli::try_toolchain_set()?;
    let req = ResolveRequest {
        search_path: search_path.to_vec(),
        modules: modules.to_vec(),
        level: match level {
            OLeanLevel::Exported => 0,
            OLeanLevel::Server => 1,
            OLeanLevel::Private => 2,
        },
        toolchain_dir,
        lean_version: lean_rt::patches::active().version.to_owned(),
    };
    let temp = crate::cli::TempDir::try_new("leap-resolve-imports")
        .map_err(|e| format!("create temporary directory for import resolution: {e}"))?;
    let req_path = temp.path().join("request.bin");
    let resp_path = temp.path().join("response.bin");
    let req_bytes = bincode::serialize(&req).map_err(|e| format!("serialize import resolution request: {e}"))?;
    std::fs::write(&req_path, &req_bytes).map_err(|e| format!("{}: {e}", req_path.display()))?;

    let exe = helper_exe()?;
    let mut cmd = Command::new(&exe);
    cmd.arg("--resolve-import-set")
        .arg(&req_path)
        .arg(&resp_path)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_LANES")
        .env_remove("LEAP_EXACT_SET")
        .env_remove("LEAP_EXACT_TARGETS")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_OBSERVED_UNTIL")
        .env_remove("LEAP_OBSERVED_AFTER_RENAME")
        .env_remove("LEAP_OBSERVED_AFTER_SEP")
        .env_remove("LEAP_OBSERVED_AFTER_OUT")
        .env_remove("LEAP_LAKE_CONFIG_FROM")
        .env_remove("LEAP_LAKE_CONFIG_TO")
        .env_remove("LEAP_NATIVES_CHILD_ENV_START")
        .env_remove("LEAP_NATIVES_CHILD_PATH")
        .env_remove("LEAP_NATIVES_CHILD_NO_CACHE")
        .env_remove("LEAP_NATIVES_CHILD_TOOLCHAIN")
        .env_remove(crate::build::DEFER_ROOTS)
        .env_remove(crate::build::ONLY_CACHED);
    for v in crate::build::recovery::LANE_VARIABLES {
        cmd.env_remove(v);
    }
    if let Some(lp) = lean_path_prefix(search_path) {
        cmd.env("LEAN_PATH", lp);
    } else {
        cmd.env_remove("LEAN_PATH");
    }
    let out = cmd.output().map_err(|e| format!("run import resolver {}: {e}", exe.display()))?;
    if resp_path.is_file() {
        let bytes = std::fs::read(&resp_path).map_err(|e| format!("{}: {e}", resp_path.display()))?;
        return bincode::deserialize(&bytes).map_err(|e| format!("parse import resolution response: {e}"));
    }
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_owned();
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let detail = if !stderr.is_empty() { stderr } else { stdout };
    if detail.is_empty() {
        Err(format!("import resolution failed with {}", out.status))
    } else {
        Err(detail)
    }
}

fn helper_exe() -> Result<PathBuf, String> {
    #[cfg(test)]
    if let Ok(p) = std::env::current_exe()
        && let Some(bin) = p.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
    {
        return Ok(bin);
    }
    leap_sys::process::current_exe().map_err(|e| format!("locate leap-elab executable: {e}"))
}

/// Extract the non-toolchain prefix of `Lean.searchPathRef` entries so `Workspace::found_builds`
/// and `plan_olean_search_path` inside the resolver see the exact search path the program set.
fn lean_path_prefix(search_path: &[String]) -> Option<String> {
    let libs = crate::cli::toolchain_libs();
    let mut prefix = Vec::new();
    for entry in search_path {
        let real = lean_path::real_path(Path::new(if entry.is_empty() { "." } else { entry }));
        if libs.iter().any(|l| *l == real) {
            break;
        }
        prefix.push(entry.as_str());
    }
    (!prefix.is_empty()).then(|| prefix.join(":"))
}

fn stamp_cache_path(toolchain_key: &Hash, req: &ResolveRequest) -> PathBuf {
    let mut h = blake3::Hasher::new();
    h.update(IMPORT_SET_CACHE_VERSION);
    h.update(toolchain_key);
    h.update(&[req.level]);
    h.update(&(req.search_path.len() as u64).to_le_bytes());
    for entry in &req.search_path {
        h.update(&(entry.len() as u64).to_le_bytes());
        h.update(entry.as_bytes());
    }
    h.update(&(req.modules.len() as u64).to_le_bytes());
    for m in &req.modules {
        h.update(&(m.len() as u64).to_le_bytes());
        h.update(m.as_bytes());
    }
    crate::elab::lean_meta::cache_dir()
        .join("import-sets")
        .join(format!("{}.bin", hex(h.finalize().as_bytes())))
}

/// Return a previously resolved import closure when every watched `.olean`/workspace-set file stamp
/// and every resolved `.oleap` artifact is still intact on disk.
pub(crate) fn try_load_cached(toolchain: &DependencySet, req: &ResolveRequest) -> Option<ResolveResponse> {
    let path = stamp_cache_path(&toolchain.key(), req);
    let bytes = std::fs::read(&path).ok()?;
    let entry: StampCacheEntry = bincode::deserialize(&bytes).ok()?;
    let stamps_ok = par::map(&entry.watched, |(p, expected)| {
        plan_cache::stamp(p).map(|s| s.parts()) == *expected
    });
    if !stamps_ok.into_iter().all(|ok| ok) {
        return None;
    }
    let artifacts_ok = par::map(&entry.modules, |m| m.artifact_path.is_file());
    if !artifacts_ok.into_iter().all(|ok| ok) {
        return None;
    }
    let kernel_image = lookup_dep_kernel_image(toolchain, &entry.modules, entry.set_key);
    Some(ResolveResponse {
        ok: true,
        error: None,
        modules: entry.modules,
        kernel_image,
    })
}

pub(crate) fn save_cached(
    toolchain: &DependencySet,
    req: &ResolveRequest,
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    modules: &[ResolvedModule],
    set_key: Option<Hash>,
) {
    if output::skip_cache_writes() {
        return;
    }
    let path = stamp_cache_path(&toolchain.key(), req);
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let entry = StampCacheEntry { watched, modules: modules.to_vec(), set_key };
    if let Ok(bytes) = bincode::serialize(&entry) {
        let _ = crate::cli::write_atomic(&path, &bytes);
    }
}

/// Ensure each resolved non-toolchain `.oleap` artifact is present inside the user cache store
/// (`~/.cache/leap/artifacts`), which the kernel worker's `ImportCachedSection` validates.
pub(crate) fn ensure_in_user_cache(modules: &mut [ResolvedModule]) {
    let store = crate::elab::lean_meta::cache_dir().join("artifacts");
    let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
    let results: Vec<Option<(PathBuf, bool)>> = par::map(modules, |m| {
        let in_cache = crate::artifact::path(&store, &m.hash);
        if in_cache.is_file() {
            return Some((in_cache, true));
        }
        if let Some(ro) = &readonly_store {
            let in_ro = crate::artifact::path(ro, &m.hash);
            if in_ro.is_file() {
                return Some((in_ro, true));
            }
        }
        if output::skip_cache_writes() {
            return None;
        }
        if let Some(parent) = in_cache.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if std::fs::hard_link(&m.artifact_path, &in_cache).is_ok() {
            return Some((in_cache, true));
        }
        let tmp = in_cache.with_extension(format!("tmp-{}", leap_sys::fs::unique_name()));
        if std::fs::copy(&m.artifact_path, &tmp).is_ok() {
            if std::fs::rename(&tmp, &in_cache).is_ok() {
                return Some((in_cache, true));
            }
            let _ = std::fs::remove_file(&tmp);
            if in_cache.is_file() {
                return Some((in_cache, true));
            }
        }
        None
    });
    for (m, updated) in modules.iter_mut().zip(results) {
        if let Some((path, cached)) = updated {
            m.artifact_path = path;
            m.from_user_cache = cached;
        }
    }
}

/// Record file stamps for all stock `.olean`/`.ir` parts and optional workspace Leap set metadata
/// that determine whether this resolved import closure is still up to date.
pub(crate) fn collect_watched_files(
    search_path: &[String],
    project_dirs: &[PathBuf],
    modules: &[ResolvedModule],
) -> Vec<(PathBuf, Option<(u64, i64, u64, u64)>)> {
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut seen: FxHashSet<PathBuf> = Default::default();
    let mut push = |p: PathBuf| {
        if seen.insert(p.clone()) {
            paths.push(p);
        }
    };
    for dir in project_dirs {
        let set_dir = dir.join(".lake/leap/set");
        for name in ["modules.txt", "places.bin", "base-places.bin"] {
            push(set_dir.join(name));
        }
    }
    let olean_paths: Vec<Option<PathBuf>> = par::map(modules, |m| {
        lsp_env::find_olean(&m.name, search_path, &[])
    });
    for olean in olean_paths.into_iter().flatten() {
        let Some(stem) = olean.to_str().and_then(|s| s.strip_suffix("olean")) else {
            push(olean);
            continue;
        };
        for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            push(PathBuf::from(format!("{stem}{ext}")));
        }
    }
    let stamps = par::map(&paths, |p| plan_cache::stamp(p).map(|s| s.parts()));
    paths.into_iter().zip(stamps).collect()
}

/// Look up an existing cached dependency kernel image (exact set key or covering superset image)
/// whose toolchain prefix and module artifact/kernel hashes match `modules`.
pub(crate) fn lookup_dep_kernel_image(
    toolchain: &DependencySet,
    modules: &[ResolvedModule],
    set_key: Option<Hash>,
) -> Option<ResolvedKernelImage> {
    if modules.is_empty() {
        return None;
    }
    let source = crate::elab::lean_meta::cache_dir();
    let root = cache::cache_root(&source);
    let tc_len = toolchain.modules.len();

    // 1. Exact dependency-set kernel image match.
    if let Some(key_hash) = set_key {
        let key = cache::KernelImageKeys::dependencies().key(&key_hash);
        if let Some((dir, _lease)) = cache::try_lease_existing(&root, &key) {
            let image_path = dir.join("kernel.image");
            if image_path.is_file()
                && let Some(secs) = driver::try_read_dep_kernel_sections(&key_hash, tc_len + modules.len(), &source)
            {
                let mut module_slots: Vec<(String, u32)> = Vec::with_capacity(tc_len + modules.len());
                for (k, m) in toolchain.modules.iter().enumerate() {
                    module_slots.push((m.header.module.clone(), k as u32));
                }
                for (i, m) in modules.iter().enumerate() {
                    module_slots.push((m.name.clone(), (tc_len + i) as u32));
                }
                return Some(ResolvedKernelImage {
                    cache_root: root,
                    cache_key: key,
                    image_path,
                    sections: secs,
                    module_slots,
                });
            }
        }
    }

    // 2. Covering superset dependency kernel image (e.g. a full Mathlib image covering a subset).
    let tc_sections: Vec<(u32, Hash)> = toolchain
        .modules
        .iter()
        .enumerate()
        .map(|(k, m)| {
            let (_, _, h) = m.directory.place(Section::Kernel).ok()?;
            Some((k as u32, h))
        })
        .collect::<Option<Vec<_>>>()?;
    let tc_key = DependencySet::key_of(toolchain.modules.iter().map(|m| &m.hash));
    let wanted: FxHashMap<&str, Option<Hash>> = modules
        .iter()
        .map(|m| (m.name.as_str(), Some(m.hash)))
        .collect();
    let empty_extra = FxHashMap::default();
    let downloaded = || {
        let mut sets = crate::build::dependency_cache::downloaded_sets(&source)?;
        if let Some(home) = crate::elab::lean_meta::cache_base_dir() {
            sets.extend(crate::build::dependency_cache::downloaded_sets(&home)?);
        }
        Ok(sets)
    };
    let pre = checkpoint::find_dep_kernel(
        &source,
        &tc_sections,
        &tc_key,
        &wanted,
        &empty_extra,
        modules.len(),
        &downloaded,
    )?;
    let by_name: FxHashMap<&str, &checkpoint::WsKernelManifestEntry> = pre
        .manifest
        .modules
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();
    // Verify every resolved module matches both artifact hash and kernel section hash in the image.
    let kernel_hashes: Vec<Option<Hash>> = par::map(modules, |m| {
        let a = crate::artifact::Artifact::map(&m.artifact_path, &m.hash).ok()?;
        let (_, _, kh) = a.place(Section::Kernel).ok()?;
        Some(kh)
    });
    let mut module_slots = Vec::with_capacity(tc_len + modules.len());
    for (k, m) in toolchain.modules.iter().enumerate() {
        module_slots.push((m.header.module.clone(), k as u32));
    }
    for (m, kh) in modules.iter().zip(kernel_hashes) {
        let kh = kh?;
        let entry = by_name.get(m.name.as_str())?;
        if entry.artifact != m.hash || entry.kernel_hash != kh {
            return None;
        }
        module_slots.push((m.name.clone(), entry.index));
    }
    let image_path = pre.dir.join("kernel.image");
    if !image_path.is_file() {
        return None;
    }
    Some(ResolvedKernelImage {
        cache_root: root,
        cache_key: pre.cache_key,
        image_path,
        sections: pre.sections,
        module_slots,
    })
}

/// Extract non-toolchain [`ResolvedModule`] entries from a completed [`DependencySet`].
pub(crate) fn modules_from_set(toolchain_len: usize, set: &DependencySet) -> Vec<ResolvedModule> {
    let raw = &set.modules[toolchain_len..];
    let is_mod_flags: Vec<bool> = par::map(raw, |m| {
        let a = m.open();
        a.section(Section::Module)
            .ok()
            .and_then(|bytes| crate::json::from_slice_deep::<crate::build::deps::SetModuleData>(bytes).ok())
            .is_some_and(|d| d.is_module())
    });
    raw.iter()
        .zip(is_mod_flags)
        .map(|(m, is_module)| ResolvedModule {
            name: m.header.module.clone(),
            artifact_path: m.path.clone(),
            hash: m.hash,
            from_user_cache: false,
            is_module,
            direct_imports: m
                .header
                .direct
                .iter()
                .map(|i| (i.module.clone(), i.public, i.all, i.meta))
                .collect(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_path_prefix_stops_at_toolchain_lib() {
        let dir = crate::cli::TempDir::new("leap-dyn-prefix");
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let a = root.join("proj_a");
        let b = root.join("proj_b");
        let tc = root.join("tc/lib/lean");
        let after = root.join("after");
        for d in [&a, &b, &tc, &after] {
            std::fs::create_dir_all(d).unwrap();
        }
        let entries = vec![
            a.display().to_string(),
            b.display().to_string(),
            tc.display().to_string(),
            after.display().to_string(),
        ];
        let mut prefix = Vec::new();
        for entry in &entries {
            let real = lean_path::real_path(Path::new(entry));
            if real == tc {
                break;
            }
            prefix.push(entry.as_str());
        }
        assert_eq!(prefix.join(":"), format!("{}:{}", a.display(), b.display()));
    }

    #[test]
    fn watched_file_stamps_detect_modifications_and_additions() {
        let dir = crate::cli::TempDir::new("leap-dyn-stamps");
        let root = dir.path();
        let lib = root.join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        let olean = lib.join("Foo.olean");
        std::fs::write(&olean, b"v1").unwrap();
        let fake_art = root.join("foo.oleap");
        std::fs::write(&fake_art, b"art").unwrap();
        let modules = vec![ResolvedModule {
            name: "Foo".to_owned(),
            artifact_path: fake_art,
            hash: [1u8; 32],
            from_user_cache: true,
            is_module: false,
            direct_imports: Vec::new(),
        }];
        let search_path = vec![lib.display().to_string()];
        let watched = collect_watched_files(&search_path, &[], &modules);
        assert!(watched.iter().any(|(p, st)| *p == olean && st.is_some()));
        assert!(watched.iter().any(|(p, st)| p.ends_with("Foo.olean.private") && st.is_none()));
        // All stamps match before modification.
        assert!(watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        // Mutating `.olean` invalidates the stamp.
        std::fs::write(&olean, b"v2-longer").unwrap();
        assert!(!watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
    }
}
