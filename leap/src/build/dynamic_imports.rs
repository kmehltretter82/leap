//! Resolve `LEAN_PATH` workspaces and standalone `.olean` directories into verified [`DependencySet`]s
//! for running Lean programs (launcher executables and `lean --run`) so `Lean.importModules` reuses
//! Leap's standard snapshot, `Images`, and kernel-image pipeline without custom mid-process loading.
//!
//! Resolution reads `LEAN_PATH` at process launch (programs that mutate `Lean.searchPathRef` after
//! startup without setting `LEAN_PATH` run on their own set). Stock `.olean` files are converted with
//! `untraced_olean: true` (matching stock `Lean.importModules`, which does not require Lake `.trace`
//! files; when a `.trace` is present, `StockFiles::of_or_untraced` still validates it via `StockFiles::of`).
#![forbid(unsafe_code)]

use crate::artifact::{Artifact, Hash, hex, of_hex};
use crate::build::{deps::DependencySet, deps::Layers, deps::acquire_reader_lease, lean_path, output, par, plan::Plan, plan_cache};
use rustc_hash::{FxHashMap, FxHashSet};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const LEAN_PATH_SET_CACHE_VERSION: &[u8] = b"leap-lean-path-set-v1";

#[derive(serde::Serialize, serde::Deserialize)]
struct StampCacheEntry {
    /// Watched file and directory stamps `(path, stamp)` whose change invalidates `set_dir`.
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    /// Content-addressed set directory in `~/.cache/leap/sets/<key>` (already verified when written).
    set_dir: PathBuf,
}

/// Split `LEAN_PATH` entries and take the prefix before any directory belonging to `toolchain_libs`.
pub(crate) fn lean_path_prefix_with_libs(lean_path: &str, toolchain_libs: &[PathBuf]) -> Vec<String> {
    let mut prefix = Vec::new();
    for entry in lean_path.split(':') {
        if entry.is_empty() {
            continue;
        }
        let real = lean_path::real_path(Path::new(entry));
        if toolchain_libs.iter().any(|l| *l == real) {
            break;
        }
        prefix.push(entry.to_owned());
    }
    prefix
}

/// Extract the non-toolchain prefix of `LEAN_PATH`.
pub(crate) fn lean_path_prefix(lean_path: &str) -> Vec<String> {
    lean_path_prefix_with_libs(lean_path, &crate::cli::toolchain_libs())
}

/// Check whether `roots` (plus any local module header graph `extra_imports`) transitively import
/// `Lean.Environment` (where `Lean.importModules` is defined). Programs that do not import it cannot
/// call `Lean.importModules` and skip `LEAN_PATH` workspace resolution.
pub(crate) fn imports_lean_environment(
    toolchain: &DependencySet,
    roots: &[String],
    extra_imports: &FxHashMap<String, Vec<String>>,
) -> bool {
    let tc_imports: FxHashMap<&str, Vec<&str>> = toolchain
        .modules
        .iter()
        .map(|m| (m.header.module.as_str(), m.header.direct.iter().map(|i| i.module.as_str()).collect()))
        .collect();
    let mut seen: FxHashSet<&str> = FxHashSet::default();
    let mut stack: Vec<&str> = roots.iter().map(String::as_str).collect();
    while let Some(m) = stack.pop() {
        if m == "Lean.Environment" {
            return true;
        }
        if !seen.insert(m) {
            continue;
        }
        if let Some(imps) = extra_imports.get(m) {
            stack.extend(imps.iter().map(String::as_str));
        } else if let Some(imps) = tc_imports.get(m) {
            stack.extend(imps.iter().copied());
        }
    }
    false
}

/// Recursively scan `root` for `.olean` files, returning `(module_name, olean_path)` and every
/// scanned directory (so callers can watch directory mtimes against newly added shadowing `.olean`s).
pub(crate) fn scan_olean_dir(root: &Path) -> (Vec<(String, PathBuf)>, Vec<PathBuf>) {
    let mut found = Vec::new();
    let mut dirs = Vec::new();
    fn walk(base: &Path, cur: &Path, prefix: &str, found: &mut Vec<(String, PathBuf)>, dirs: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(cur) else { return };
        dirs.push(cur.to_path_buf());
        let mut entries: Vec<_> = rd.flatten().collect();
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let Ok(ft) = entry.file_type() else { continue };
            let Some(name) = entry.file_name().to_str().map(str::to_owned) else { continue };
            if ft.is_dir() {
                let next = if prefix.is_empty() { name } else { format!("{prefix}.{name}") };
                walk(base, &path, &next, found, dirs);
            } else if ft.is_file()
                && let Some(stem) = name.strip_suffix(".olean")
            {
                let mod_name = if prefix.is_empty() { stem.to_owned() } else { format!("{prefix}.{stem}") };
                found.push((mod_name, path));
            }
        }
    }
    if root.is_dir() {
        walk(root, root, "", &mut found, &mut dirs);
    }
    (found, dirs)
}

fn stamp_cache_path(toolchain_key: &Hash, entries: &[String]) -> PathBuf {
    let mut h = blake3::Hasher::new();
    h.update(LEAN_PATH_SET_CACHE_VERSION);
    h.update(toolchain_key);
    h.update(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        h.update(&(entry.len() as u64).to_le_bytes());
        h.update(entry.as_bytes());
    }
    crate::elab::lean_meta::cache_dir()
        .join("lean-path-sets")
        .join(format!("{}.bin", hex(h.finalize().as_bytes())))
}

/// Collect stamps for workspace `.lake/leap/set` metadata, scanned `LEAN_PATH` directories (so a new
/// `.olean` added to an earlier directory that shadows a module invalidates the cache), and every
/// `.olean`/`.ir` part of `olean_paths`.
pub(crate) fn collect_watched_stamps(
    project_dirs: &[PathBuf],
    watched_dirs: &[PathBuf],
    olean_paths: &[PathBuf],
    extra_files: &[PathBuf],
) -> Vec<(PathBuf, Option<(u64, i64, u64, u64)>)> {
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut seen: FxHashSet<PathBuf> = FxHashSet::default();
    let mut push = |p: PathBuf| {
        if seen.insert(p.clone()) {
            paths.push(p);
        }
    };
    for dir in project_dirs {
        let set_dir = dir.join(".lake/leap/set");
        push(set_dir.clone());
        for name in ["modules.txt", "places.bin", "base-places.bin"] {
            push(set_dir.join(name));
        }
    }
    for dir in watched_dirs {
        push(dir.clone());
    }
    for file in extra_files {
        push(file.clone());
    }
    for olean in olean_paths {
        let Some(stem) = olean.to_str().and_then(|s| s.strip_suffix("olean")) else {
            push(olean.clone());
            continue;
        };
        for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            push(PathBuf::from(format!("{stem}{ext}")));
        }
    }
    let stamps = par::map(&paths, |p| plan_cache::stamp(p).map(|s| s.parts()));
    paths.into_iter().zip(stamps).collect()
}

pub(crate) fn try_load_cached_set(toolchain: &DependencySet, entries: &[String]) -> Option<PathBuf> {
    let path = stamp_cache_path(&toolchain.key(), entries);
    let bytes = std::fs::read(&path).ok()?;
    let entry: StampCacheEntry = bincode::deserialize(&bytes).ok()?;
    if !DependencySet::is_complete(&entry.set_dir) {
        return None;
    }
    let ok = par::map(&entry.watched, |(p, expected)| {
        plan_cache::stamp(p).map(|s| s.parts()) == *expected
    });
    if ok.into_iter().all(|v| v) {
        Some(entry.set_dir)
    } else {
        None
    }
}

pub(crate) fn save_cached_set(
    toolchain: &DependencySet,
    entries: &[String],
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    set_dir: &Path,
) {
    if output::skip_cache_writes() {
        return;
    }
    let path = stamp_cache_path(&toolchain.key(), entries);
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let entry = StampCacheEntry { watched, set_dir: set_dir.to_path_buf() };
    if let Ok(bytes) = bincode::serialize(&entry) {
        let _ = crate::cli::write_atomic(&path, &bytes);
    }
}

/// True when `path` is the exact same file (device + inode) as `other`.
fn same_file(path: &Path, other: &Path) -> bool {
    let (Ok(a), Ok(b)) = (std::fs::metadata(path), std::fs::metadata(other)) else {
        return false;
    };
    a.dev() == b.dev() && a.ino() == b.ino()
}

/// Copy `src` into a private staging store under `staging_store` and cryptographically verify its
/// header, directory, and every section against `hash` (`Artifact::verify`). Foreign artifacts are
/// never placed in `~/.cache/leap/artifacts/`.
fn verify_and_stage_one(
    mod_name: &str,
    src: &Path,
    hash: &Hash,
    user_store: &Path,
    readonly_store: Option<&Path>,
    staging_store: &Path,
) -> Result<(), String> {
    let in_user = crate::artifact::path(user_store, hash);
    if same_file(src, &in_user) {
        return Ok(());
    }
    if let Some(ro) = readonly_store
        && same_file(src, &crate::artifact::path(ro, hash))
    {
        return Ok(());
    }
    let staged = crate::artifact::path(staging_store, hash);
    if !staged.is_file() {
        if let Some(parent) = staged.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::copy(src, &staged).map_err(|e| format!("{mod_name}: copy {} for verification: {e}", src.display()))?;
    }
    let art = Artifact::map(&staged, hash).map_err(|e| format!("{mod_name}: {e}"))?;
    art.verify().map_err(|e| format!("{mod_name}: {e}"))
}

/// Persist a verified, content-addressed [`DependencySet`] in `~/.cache/leap/sets/<key>` from
/// `modules` (non-toolchain modules over `toolchain`), cryptographically verifying every artifact that
/// is not already the same file as an entry in the user's artifact store (without writing foreign
/// artifacts into `~/.cache/leap/artifacts/`).
pub(crate) fn persist_verified_set(
    toolchain: &DependencySet,
    ws_modules: &[(String, Hash, PathBuf)],
    layers_base: Option<usize>,
) -> Result<PathBuf, String> {
    let cache = crate::elab::lean_meta::cache_dir();
    let user_store = cache.join("artifacts");
    let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
    let tc_len = toolchain.modules.len();
    let layers = Layers {
        toolchain: tc_len,
        base: layers_base.unwrap_or(tc_len + ws_modules.len()),
    };
    let mut key_h = blake3::Hasher::new();
    key_h.update(&DependencySet::key_of(
        toolchain.modules.iter().map(|m| &m.hash).chain(ws_modules.iter().map(|(_, h, _)| h)),
    ));
    key_h.update(layers.text().as_bytes());
    let key = *key_h.finalize().as_bytes();
    let set_dir = cache.join("sets").join(hex(&key));

    // Always verify foreign artifacts (outside `~/.cache/leap/artifacts/`) before trusting or reusing `set_dir`,
    // so a tampered file in a foreign `.lake/leap/set` is rejected even if a prior clean set exists under `key`.
    let staging = crate::cli::TempDir::try_new("leap-verify-artifacts")
        .map_err(|e| format!("create staging directory for artifact verification: {e}"))?;
    let staging_store = staging.path().join("artifacts");
    let checks: Vec<Result<(), String>> = par::map(ws_modules, |(name, hash, path)| {
        verify_and_stage_one(name, path, hash, &user_store, readonly_store.as_deref(), &staging_store)
    });
    for r in checks {
        r?;
    }

    if !DependencySet::is_complete(&set_dir) {
        if let Some(parent) = set_dir.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let pairs: Vec<(String, Hash)> = ws_modules.iter().map(|(n, h, _)| (n.clone(), *h)).collect();
        let mut stores: Vec<&Path> = vec![staging_store.as_path(), user_store.as_path()];
        if let Some(ro) = readonly_store.as_deref() {
            stores.push(ro);
        }
        DependencySet::write_from_stores(
            &set_dir,
            toolchain,
            &stores,
            &pairs,
            &toolchain.dir.join("head.jsonl"),
            Some(layers),
        )?;
    }
    let roots = cache.join("roots");
    let root = roots.join(hex(&key));
    let _ = std::fs::create_dir_all(&roots);
    if root.symlink_metadata().is_err() {
        let _ = std::os::unix::fs::symlink(&set_dir, &root);
    }
    Ok(set_dir)
}

/// Combine a verified `LEAN_PATH` workspace set (`ws_set`, over `toolchain`) with a program's own
/// modules (`program_modules`), failing on any same-name module whose artifact hash differs.
/// The combined set sets `layers.base = ws_set.modules.len()` so `driver.rs` splits off only the
/// program's suffix as `program_extra` and reuses `ws_set`'s snapshot, `Images`, and `kernel.image`.
pub(crate) fn combine_program_with_workspace_set(
    toolchain: &DependencySet,
    ws_set: &DependencySet,
    program_modules: &[(String, Hash)],
    program_store: &Path,
) -> Result<PathBuf, String> {
    let tc_len = toolchain.modules.len();
    if ws_set.modules.len() < tc_len {
        return Err("LEAN_PATH workspace set is not over the active toolchain".into());
    }
    let ws_by_name: FxHashMap<&str, Hash> = ws_set.modules[tc_len..]
        .iter()
        .map(|m| (m.header.module.as_str(), m.hash))
        .collect();
    let mut program_only: Vec<(String, Hash)> = Vec::new();
    for (name, hash) in program_modules {
        if let Some(&ws_hash) = ws_by_name.get(name.as_str()) {
            if ws_hash != *hash {
                return Err(format!(
                    "module `{name}` on LEAN_PATH (artifact {}) differs from the version in this program (artifact {})",
                    hex(&ws_hash),
                    hex(hash),
                ));
            }
        } else {
            program_only.push((name.clone(), *hash));
        }
    }
    if program_only.is_empty() {
        return Ok(ws_set.dir.clone());
    }
    let layers = Layers {
        toolchain: tc_len,
        base: ws_set.modules.len(),
    };
    let mut key_h = blake3::Hasher::new();
    key_h.update(&DependencySet::key_of(
        ws_set.modules.iter().map(|m| &m.hash).chain(program_only.iter().map(|(_, h)| h)),
    ));
    key_h.update(layers.text().as_bytes());
    let key = *key_h.finalize().as_bytes();
    let cache = crate::elab::lean_meta::cache_dir();
    let set_dir = cache.join("sets").join(hex(&key));
    if !DependencySet::is_complete(&set_dir) {
        if let Some(parent) = set_dir.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
        let mut stores: Vec<&Path> = vec![program_store];
        if let Some(ro) = readonly_store.as_deref() {
            stores.push(ro);
        }
        DependencySet::write_from_stores(
            &set_dir,
            ws_set,
            &stores,
            &program_only,
            &ws_set.dir.join("head.jsonl"),
            Some(layers),
        )?;
    }
    let roots = cache.join("roots");
    let root = roots.join(hex(&key));
    let _ = std::fs::create_dir_all(&roots);
    if root.symlink_metadata().is_err() {
        let _ = std::os::unix::fs::symlink(&set_dir, &root);
    }
    Ok(set_dir)
}

/// Outermost ancestor `dir` of `entry` such that `entry` is under `dir/.lake` and `dir` is a Lake
/// workspace (has a lakefile or a complete `.lake/leap/set`).
fn find_project_root(entry: &Path) -> Option<PathBuf> {
    let real = lean_path::real_path(entry);
    let mut best = None;
    for anc in real.ancestors() {
        if real.starts_with(anc.join(".lake"))
            && (crate::cli::has_lakefile(anc) || DependencySet::is_complete(&anc.join(".lake/leap/set")))
        {
            best = Some(anc.to_path_buf());
        }
    }
    best
}

/// Read `(module, hash, artifact_path)` entries after `toolchain` from a complete `.lake/leap/set`,
/// returning `Ok(None)` when the set is for another format or toolchain.
fn read_leap_set_entries(
    toolchain: &DependencySet,
    set_dir: &Path,
) -> Result<Option<(Vec<(String, Hash, PathBuf)>, Option<std::time::SystemTime>)>, String> {
    let format = match std::fs::read_to_string(set_dir.join("format")) {
        Ok(f) => f,
        Err(_) => return Ok(None),
    };
    if format.trim() != hex(&crate::artifact::toolchain()) {
        return Ok(None);
    }
    let text = std::fs::read_to_string(set_dir.join("modules.txt"))
        .map_err(|e| format!("{}: {e}", set_dir.join("modules.txt").display()))?;
    let mtime = std::fs::metadata(set_dir.join("modules.txt")).ok().and_then(|m| m.modified().ok());
    let mut listed = Vec::new();
    for line in text.lines() {
        let Some((name, hash_hex)) = line.rsplit_once(' ') else {
            return Err(format!("{}: malformed modules.txt line", set_dir.display()));
        };
        let hash = of_hex(hash_hex).map_err(|e| format!("{}: {name}: {e}", set_dir.display()))?;
        listed.push((name.to_owned(), hash));
    }
    let tc_len = toolchain.modules.len();
    if listed.len() < tc_len
        || listed[..tc_len]
            .iter()
            .zip(&toolchain.modules)
            .any(|((n, h), m)| n != &m.header.module || h != &m.hash)
    {
        return Ok(None);
    }
    let store = set_dir.join("artifacts");
    let entries = listed
        .into_iter()
        .skip(tc_len)
        .map(|(n, h)| {
            let p = crate::artifact::path(&store, &h);
            (n, h, p)
        })
        .collect();
    Ok(Some((entries, mtime)))
}

/// Convert stock `.olean` files `oleans` over `base_dir` via Leap's standard `build --plan`
/// (`olean_only: true`, `untraced_olean: true`), returning converted `(module, hash, artifact_path)`
/// entries in topological order.
fn convert_stock_oleans(
    base_dir: &Path,
    base_names: &FxHashSet<String>,
    oleans: &[(String, PathBuf)],
) -> Result<Vec<(String, Hash, PathBuf)>, String> {
    let headers: Vec<Result<(String, PathBuf, bool, Vec<crate::build::plan::Import>), String>> =
        par::map(oleans, |(name, path)| {
            crate::elab::lean_meta::stock_header_or_untraced(path)
                .map(|(is_mod, imps)| (name.clone(), path.clone(), is_mod, imps))
                .map_err(|e| format!("{name} ({}): {e}", path.display()))
        });
    let mut by_name: FxHashMap<String, (PathBuf, bool, Vec<crate::build::plan::Import>)> = FxHashMap::default();
    let mut order_hint: Vec<String> = Vec::with_capacity(oleans.len());
    for res in headers {
        if let Ok((name, path, is_mod, imps)) = res {
            order_hint.push(name.clone());
            by_name.insert(name, (path, is_mod, imps));
        }
    }
    // Keep only modules whose transitive imports are all in `base_names ∪ valid_oleans` (topological order).
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Ok,
        Bad,
    }
    let mut marks: FxHashMap<String, Mark> = FxHashMap::default();
    let mut ordered: Vec<crate::build::plan::Module> = Vec::new();
    fn dfs(
        name: &str,
        base_names: &FxHashSet<String>,
        by_name: &FxHashMap<String, (PathBuf, bool, Vec<crate::build::plan::Import>)>,
        marks: &mut FxHashMap<String, Mark>,
        ordered: &mut Vec<crate::build::plan::Module>,
    ) -> bool {
        if base_names.contains(name) {
            return true;
        }
        if let Some(&m) = marks.get(name) {
            return m == Mark::Ok;
        }
        let Some((path, is_mod, imps)) = by_name.get(name) else {
            return false;
        };
        marks.insert(name.to_owned(), Mark::Visiting);
        for imp in imps {
            if !dfs(&imp.module, base_names, by_name, marks, ordered) {
                marks.insert(name.to_owned(), Mark::Bad);
                return false;
            }
        }
        marks.insert(name.to_owned(), Mark::Ok);
        let mut m = crate::cli::file_module(name, path, *is_mod, imps.clone());
        m.olean = Some(path.clone());
        m.olean_as_is = Some(path.clone());
        m.untraced_olean = true;
        ordered.push(m);
        true
    }
    for name in &order_hint {
        dfs(name, base_names, &by_name, &mut marks, &mut ordered);
    }
    if ordered.is_empty() {
        return Ok(Vec::new());
    }
    let targets: Vec<String> = ordered.iter().map(|m| m.name.clone()).collect();
    let plan = Plan {
        package_of: Default::default(),
        root: None,
        targets: Vec::new(),
        elab_only_targets: Vec::new(),
        needs: Vec::new(),
        modules: ordered,
        env: Vec::new(),
        natives: Vec::new(),
        custom_targets: Vec::new(),
        leap_only: false,
        olean_only: true,
        native_files: Some(Vec::new()),
        root_lean_options: None,
        root_lean_args: Vec::new(),
        more_global_server_args: Vec::new(),
        root_server_options: None,
        git_checkouts: Vec::new(),
        lean_version: lean_rt::patches::active().version.to_owned(),
        workspace: Default::default(),
        source_hash: None,
    };
    let work = crate::cli::TempDir::try_new("leap-lean-path-convert")
        .map_err(|e| format!("create temporary conversion directory: {e}"))?;
    let plan_path = work.path().join("plan.bin");
    let out_dir = work.path().join("out");
    std::fs::create_dir_all(&out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    std::fs::write(&plan_path, plan.to_bin()).map_err(|e| format!("{}: {e}", plan_path.display()))?;

    let stderr_path = work.path().join("convert.stderr");
    let stderr_file = std::fs::File::create(&stderr_path)
        .map_err(|e| format!("{}: {e}", stderr_path.display()))?;
    let mut cmd = Command::new(leap_sys::process::current_exe().map_err(|e| e.to_string())?);
    crate::cli::own_build(&mut cmd);
    cmd.arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base_dir)
        .arg(&out_dir)
        .env("LEAP_EXACT_SET", "1")
        .env_remove("LEAP_EXACT_TARGETS")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(stderr_file));
    if targets.len() > 16 {
        let targets_file = work.path().join("targets.txt");
        std::fs::write(&targets_file, format!("{}\n", targets.join("\n")))
            .map_err(|e| format!("{}: {e}", targets_file.display()))?;
        cmd.arg("--targets-file").arg(&targets_file);
    } else {
        cmd.args(&targets);
    }
    let mut child = cmd.spawn().map_err(|e| format!("run stock .olean conversion: {e}"))?;
    let started = std::time::Instant::now();
    let mut announced = false;
    let mut last_report = started;
    let total = targets.len();
    let status_path = out_dir.join("status.jsonl");
    let count_done = || -> usize {
        std::fs::read(&status_path)
            .map(|b| b.iter().filter(|&&c| c == b'\n').count())
            .unwrap_or(0)
    };
    loop {
        match child.try_wait().map_err(|e| format!("wait for stock .olean conversion: {e}"))? {
            Some(_) => break,
            None => {
                let now = std::time::Instant::now();
                if (!announced && now.duration_since(started) >= std::time::Duration::from_secs(2))
                    || (announced && now.duration_since(last_report) >= std::time::Duration::from_secs(10))
                {
                    let done = count_done().min(total);
                    eprintln!(
                        "leap: converting stock .olean modules on LEAN_PATH ({done}/{total}, {} s)...",
                        now.duration_since(started).as_secs()
                    );
                    announced = true;
                    last_report = now;
                }
                std::thread::sleep(std::time::Duration::from_millis(250));
            }
        }
    }
    if announced {
        let done = count_done().min(total);
        eprintln!(
            "leap: converted {done}/{total} stock .olean modules on LEAN_PATH in {} s.",
            started.elapsed().as_secs()
        );
    }
    if !status_path.is_file() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(format!("converting stock .olean files on LEAN_PATH failed: {}", stderr.trim()));
    }
    let (built_raw, _) = crate::cli::built_modules(&out_dir);
    if built_raw.is_empty() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(format!("converting stock .olean files on LEAN_PATH produced no modules: {}", stderr.trim()));
    }
    let built_map: FxHashMap<String, Hash> = built_raw.into_iter().collect();
    let user_store = crate::elab::lean_meta::cache_dir().join("artifacts");
    let out_store = out_dir.join("artifacts");
    let mut good: FxHashSet<String> = base_names.clone();
    let mut result = Vec::with_capacity(built_map.len());
    for name in &targets {
        let Some(&hash) = built_map.get(name) else { continue };
        let Some((_, _, imps)) = by_name.get(name) else { continue };
        if !imps.iter().all(|i| good.contains(&i.module)) {
            continue;
        }
        good.insert(name.clone());
        let user_path = crate::artifact::path(&user_store, &hash);
        let path = if user_path.is_file() {
            user_path
        } else {
            crate::artifact::path(&out_store, &hash)
        };
        result.push((name.clone(), hash, path));
    }
    Ok(result)
}

/// Select the maximal subset of `candidates` (in topological order) whose direct imports are all
/// present with the exact artifact hashes they were built over in their own `.lake/leap/set`.
/// Returns `(ordered_accepted, rejected_names)`.
fn filter_consistent_leap_modules(
    tc_hashes: &FxHashMap<String, Hash>,
    set_hashes: &[FxHashMap<String, Hash>],
    candidates: &[(String, Hash, PathBuf, Vec<String>, usize)],
) -> (Vec<(String, Hash, PathBuf)>, Vec<String>) {
    let mut by_name: FxHashMap<&str, (Hash, &PathBuf, &[String], usize)> = FxHashMap::default();
    for (name, hash, path, direct, set_idx) in candidates {
        by_name.insert(name.as_str(), (*hash, path, direct.as_slice(), *set_idx));
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Visiting,
        Ok,
        Bad,
    }
    let mut states: FxHashMap<String, State> = FxHashMap::default();
    let mut chosen_hashes: FxHashMap<String, Hash> = tc_hashes.clone();
    let mut ordered = Vec::new();
    fn visit(
        name: &str,
        tc_hashes: &FxHashMap<String, Hash>,
        set_hashes: &[FxHashMap<String, Hash>],
        by_name: &FxHashMap<&str, (Hash, &PathBuf, &[String], usize)>,
        states: &mut FxHashMap<String, State>,
        chosen_hashes: &mut FxHashMap<String, Hash>,
        ordered: &mut Vec<(String, Hash, PathBuf)>,
    ) -> bool {
        if tc_hashes.contains_key(name) {
            return true;
        }
        if let Some(&s) = states.get(name) {
            return s == State::Ok;
        }
        let Some(&(hash, path, direct, set_idx)) = by_name.get(name) else {
            return false;
        };
        states.insert(name.to_owned(), State::Visiting);
        let own_set = &set_hashes[set_idx];
        for dep in direct {
            if !visit(dep, tc_hashes, set_hashes, by_name, states, chosen_hashes, ordered) {
                states.insert(name.to_owned(), State::Bad);
                return false;
            }
            if chosen_hashes.get(dep) != own_set.get(dep) {
                states.insert(name.to_owned(), State::Bad);
                return false;
            }
        }
        states.insert(name.to_owned(), State::Ok);
        chosen_hashes.insert(name.to_owned(), hash);
        ordered.push((name.to_owned(), hash, path.clone()));
        true
    }
    let mut rejected = Vec::new();
    for (name, _, _, _, _) in candidates {
        if !visit(name, tc_hashes, set_hashes, &by_name, &mut states, &mut chosen_hashes, &mut ordered) {
            rejected.push(name.clone());
        }
    }
    (ordered, rejected)
}

/// Resolve all non-toolchain modules reachable on `lean_path` (from `.lake/leap/set` workspaces and/or
/// stock `.olean` directories) into a verified, cached [`DependencySet`] in `~/.cache/leap/sets/<key>`.
/// Returns `Ok(None)` when `lean_path` has no non-toolchain entries or no resolvable modules.
pub(crate) fn resolve_lean_path_set(
    toolchain: &DependencySet,
    lean_path: &str,
) -> Result<Option<PathBuf>, String> {
    let entries = lean_path_prefix(lean_path);
    if entries.is_empty() {
        return Ok(None);
    }
    if let Some(dir) = try_load_cached_set(toolchain, &entries) {
        return Ok(Some(dir));
    }
    if crate::elab::lean_meta::cache_base_dir().is_none()
        && crate::elab::lean_meta::read_only_home().is_ok_and(|h| h.is_some())
    {
        return Ok(None);
    }

    let tc_names: FxHashSet<&str> = toolchain.names().collect();
    let tc_hashes: FxHashMap<String, Hash> = toolchain
        .modules
        .iter()
        .map(|m| (m.header.module.clone(), m.hash))
        .collect();
    let mut project_dirs: Vec<PathBuf> = Vec::new();
    let mut seen_projects: FxHashSet<PathBuf> = FxHashSet::default();
    let mut leases = Vec::new();
    let mut leap_set_hashes: Vec<FxHashMap<String, Hash>> = Vec::new();
    let mut leap_order: Vec<(String, Hash, PathBuf, Option<std::time::SystemTime>, usize)> = Vec::new();
    let mut leap_seen: FxHashSet<String> = FxHashSet::default();
    let mut watched_dirs: Vec<PathBuf> = Vec::new();
    let mut olean_order: Vec<(String, PathBuf)> = Vec::new();
    let mut olean_seen: FxHashMap<String, PathBuf> = FxHashMap::default();
    let mut all_olean_paths: Vec<PathBuf> = Vec::new();

    for entry in &entries {
        let entry_path = Path::new(entry);
        if let Some(proj) = find_project_root(entry_path)
            && seen_projects.insert(proj.clone())
        {
            project_dirs.push(proj.clone());
            let set_dir = proj.join(".lake/leap/set");
            if DependencySet::is_complete(&set_dir) {
                leases.push(acquire_reader_lease(&set_dir));
                if let Some((mods, mtime)) = read_leap_set_entries(toolchain, &set_dir)? {
                    let set_idx = leap_set_hashes.len();
                    let mut this_set = tc_hashes.clone();
                    for (name, hash, _) in &mods {
                        this_set.insert(name.clone(), *hash);
                    }
                    leap_set_hashes.push(this_set);
                    for (name, hash, path) in mods {
                        if !tc_names.contains(name.as_str()) && leap_seen.insert(name.clone()) {
                            leap_order.push((name, hash, path, mtime, set_idx));
                        }
                    }
                }
            }
        }
        let (found, dirs) = scan_olean_dir(entry_path);
        watched_dirs.extend(dirs);
        for (mod_name, path) in found {
            if !tc_names.contains(mod_name.as_str()) && !olean_seen.contains_key(&mod_name) {
                all_olean_paths.push(path.clone());
                olean_seen.insert(mod_name.clone(), path.clone());
                olean_order.push((mod_name, path));
            }
        }
    }

    if leap_order.is_empty() && olean_order.is_empty() {
        return Ok(None);
    }

    let user_store = crate::elab::lean_meta::cache_dir().join("artifacts");
    let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
    let is_foreign = |path: &Path, hash: &Hash| -> bool {
        !same_file(path, &crate::artifact::path(&user_store, hash))
            && !readonly_store
                .as_deref()
                .is_some_and(|ro| same_file(path, &crate::artifact::path(ro, hash)))
    };

    // Fast path: single `.lake/leap/set` with no `.olean` files on `LEAN_PATH` — already in topological order.
    if olean_order.is_empty() && leap_set_hashes.len() == 1 {
        let triples: Vec<(String, Hash, PathBuf)> =
            leap_order.into_iter().map(|(n, h, p, _, _)| (n, h, p)).collect();
        let foreign_files: Vec<PathBuf> = triples
            .iter()
            .filter(|(_, h, p)| is_foreign(p, h))
            .map(|(_, _, p)| p.clone())
            .collect();
        let set_dir = persist_verified_set(toolchain, &triples, None)?;
        let watched = collect_watched_stamps(&project_dirs, &watched_dirs, &all_olean_paths, &foreign_files);
        save_cached_set(toolchain, &entries, watched, &set_dir);
        return Ok(Some(set_dir));
    }

    // Decide per module whether `.lake/leap/set` or a newer stock `.olean` wins.
    let mut leap_candidates: Vec<(String, Hash, PathBuf, usize)> = Vec::new();
    let mut leap_candidate_names: FxHashSet<String> = FxHashSet::default();
    let mut oleans_to_convert: Vec<(String, PathBuf)> = Vec::new();
    let mut olean_queued: FxHashSet<String> = FxHashSet::default();
    for (name, hash, path, set_mtime, set_idx) in leap_order {
        let olean_is_newer = olean_seen.get(&name).is_some_and(|op| {
            let om = std::fs::metadata(op).ok().and_then(|m| m.modified().ok());
            match (om, set_mtime) {
                (Some(o), Some(s)) => o > s,
                _ => false,
            }
        });
        if olean_is_newer {
            let op = olean_seen[&name].clone();
            if olean_queued.insert(name.clone()) {
                oleans_to_convert.push((name, op));
            }
        } else {
            leap_candidate_names.insert(name.clone());
            leap_candidates.push((name, hash, path, set_idx));
        }
    }
    for (name, path) in olean_order {
        if !leap_candidate_names.contains(&name) && olean_queued.insert(name.clone()) {
            oleans_to_convert.push((name, path));
        }
    }

    // Topologically order `leap_candidates` whose transitive imports all lie in `toolchain ∪ leap_base`
    // with the exact artifact hashes each module was built over in its own `.lake/leap/set`.
    let leap_base: Vec<(String, Hash, PathBuf)> = if leap_candidates.is_empty() {
        Vec::new()
    } else {
        let mapped: Vec<Result<(String, Hash, PathBuf, Vec<String>, usize), String>> =
            par::map(&leap_candidates, |(name, hash, path, set_idx)| {
                let art = Artifact::map(path, hash).map_err(|e| format!("{name}: {e}"))?;
                let direct = art.header.direct.iter().map(|i| i.module.clone()).collect();
                Ok((name.clone(), *hash, path.clone(), direct, *set_idx))
            });
        let mut parsed = Vec::with_capacity(mapped.len());
        for res in mapped {
            parsed.push(res?);
        }
        let (ordered, rejected) = filter_consistent_leap_modules(&tc_hashes, &leap_set_hashes, &parsed);
        for name in rejected {
            if let Some(op) = olean_seen.get(&name)
                && olean_queued.insert(name.clone())
            {
                oleans_to_convert.push((name, op.clone()));
            }
        }
        ordered
    };

    let foreign_files: Vec<PathBuf> = leap_base
        .iter()
        .filter(|(_, h, p)| is_foreign(p, h))
        .map(|(_, _, p)| p.clone())
        .collect();
    let leap_base_dir = if leap_base.is_empty() {
        toolchain.dir.clone()
    } else {
        persist_verified_set(toolchain, &leap_base, None)?
    };
    if oleans_to_convert.is_empty() {
        if leap_base.is_empty() {
            return Ok(None);
        }
        let watched = collect_watched_stamps(&project_dirs, &watched_dirs, &all_olean_paths, &foreign_files);
        save_cached_set(toolchain, &entries, watched, &leap_base_dir);
        return Ok(Some(leap_base_dir));
    }

    let mut base_names: FxHashSet<String> = tc_names.iter().map(|s| (*s).to_owned()).collect();
    base_names.extend(leap_base.iter().map(|(n, _, _)| n.clone()));
    let converted = convert_stock_oleans(&leap_base_dir, &base_names, &oleans_to_convert)?;
    let mut all_ws = leap_base;
    all_ws.extend(converted);
    if all_ws.is_empty() {
        return Ok(None);
    }
    let set_dir = persist_verified_set(toolchain, &all_ws, None)?;
    drop(leases);
    let watched = collect_watched_stamps(&project_dirs, &watched_dirs, &all_olean_paths, &foreign_files);
    save_cached_set(toolchain, &entries, watched, &set_dir);
    Ok(Some(set_dir))
}

/// If a launcher program (at `program_set_dir`) transitively imports `Lean.Environment` and
/// `lean_path` has non-toolchain entries, resolve those entries into a verified workspace set and
/// combine them under the program's modules so `driver.rs` splits off only the program suffix.
pub(crate) fn extend_program_set_for_lean_path(
    toolchain: &DependencySet,
    program_set_dir: &Path,
    lean_path: &str,
) -> Result<Option<PathBuf>, String> {
    if lean_path_prefix(lean_path).is_empty() {
        return Ok(None);
    }
    let prog_set = DependencySet::load(program_set_dir);
    let tc_len = toolchain.modules.len();
    if prog_set.modules.len() < tc_len {
        return Ok(None);
    }
    let mut own_roots = Vec::with_capacity(prog_set.modules.len() - tc_len);
    let mut extra_imports: FxHashMap<String, Vec<String>> = FxHashMap::default();
    let mut own_pairs = Vec::with_capacity(prog_set.modules.len() - tc_len);
    for m in &prog_set.modules[tc_len..] {
        own_roots.push(m.header.module.clone());
        extra_imports.insert(
            m.header.module.clone(),
            m.header.direct.iter().map(|i| i.module.clone()).collect(),
        );
        own_pairs.push((m.header.module.clone(), m.hash));
    }
    if !imports_lean_environment(toolchain, &own_roots, &extra_imports) {
        return Ok(None);
    }
    let Some(ws_dir) = resolve_lean_path_set(toolchain, lean_path)? else {
        return Ok(None);
    };
    let ws_set = DependencySet::load(&ws_dir);
    let combined = combine_program_with_workspace_set(
        toolchain,
        &ws_set,
        &own_pairs,
        &prog_set.dir.join("artifacts"),
    )?;
    Ok(Some(combined))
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
        let lp = format!("{}:{}:{}:{}", a.display(), b.display(), tc.display(), after.display());
        let got = lean_path_prefix_with_libs(&lp, std::slice::from_ref(&tc));
        assert_eq!(got, vec![a.display().to_string(), b.display().to_string()]);
    }

    #[test]
    fn watched_stamps_detect_modifications_and_new_shadowing_files() {
        let dir = crate::cli::TempDir::new("leap-dyn-stamps");
        let root = dir.path();
        let early = root.join("early");
        let late = root.join("late");
        std::fs::create_dir_all(&early).unwrap();
        std::fs::create_dir_all(&late).unwrap();
        let olean = late.join("Foo.olean");
        std::fs::write(&olean, b"v1").unwrap();
        let (found_early, dirs_early) = scan_olean_dir(&early);
        let (found_late, dirs_late) = scan_olean_dir(&late);
        assert!(found_early.is_empty());
        assert_eq!(found_late.len(), 1);
        let mut dirs = dirs_early;
        dirs.extend(dirs_late);
        let watched = collect_watched_stamps(&[], &dirs, &[olean.clone()], &[]);
        assert!(watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        // Mutating `.olean` invalidates the stamp.
        std::fs::write(&olean, b"v2-longer").unwrap();
        assert!(!watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        // Re-snapshot, then add a shadowing `.olean` in the earlier directory.
        let watched2 = collect_watched_stamps(&[], &dirs, &[olean], &[]);
        assert!(watched2.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(early.join("Foo.olean"), b"shadow").unwrap();
        assert!(!watched2.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
    }

    #[test]
    fn verify_and_stage_rejects_tampered_artifact_without_polluting_user_store() {
        let dir = crate::cli::TempDir::new("leap-dyn-tamper");
        let root = dir.path();
        let user_store = root.join("user-artifacts");
        let staging_store = root.join("staging-artifacts");
        std::fs::create_dir_all(&user_store).unwrap();
        let bad_file = root.join("tampered.oleap");
        std::fs::write(&bad_file, b"not-a-valid-oleap-artifact").unwrap();
        let claimed_hash = [7u8; 32];
        let err = verify_and_stage_one("Tampered", &bad_file, &claimed_hash, &user_store, None, &staging_store)
            .expect_err("tampered artifact must be rejected");
        assert!(err.contains("Tampered"), "unexpected error: {err}");
        assert!(!crate::artifact::path(&user_store, &claimed_hash).exists());
    }

    #[test]
    fn find_project_root_picks_outermost_workspace() {
        let dir = crate::cli::TempDir::new("leap-dyn-root");
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let ws = root.join("mathlib");
        let dep_lib = ws.join(".lake/packages/batteries/.lake/build/lib/lean");
        let standalone = root.join("standalone");
        std::fs::create_dir_all(&dep_lib).unwrap();
        std::fs::create_dir_all(&standalone).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"mathlib\"\n").unwrap();
        std::fs::write(ws.join(".lake/packages/batteries/lakefile.toml"), "name = \"batteries\"\n").unwrap();
        assert_eq!(find_project_root(&dep_lib), Some(ws.clone()));
        assert_eq!(find_project_root(&ws.join(".lake/build/lib/lean")), Some(ws));
        assert_eq!(find_project_root(&standalone), None);
    }

    #[test]
    fn filter_consistent_leap_modules_rejects_mismatched_import_hashes_across_sets() {
        let mut tc_hashes = FxHashMap::default();
        tc_hashes.insert("Init".to_owned(), [0u8; 32]);
        let shared_v1 = [1u8; 32];
        let shared_v2 = [2u8; 32];
        let only_a_h = [3u8; 32];
        let only_b_h = [4u8; 32];
        let indep_b_h = [5u8; 32];

        let mut set_a = tc_hashes.clone();
        set_a.insert("Shared".to_owned(), shared_v1);
        set_a.insert("OnlyA".to_owned(), only_a_h);

        let mut set_b = tc_hashes.clone();
        set_b.insert("Shared".to_owned(), shared_v2);
        set_b.insert("OnlyB".to_owned(), only_b_h);
        set_b.insert("IndepB".to_owned(), indep_b_h);

        let candidates = vec![
            ("Shared".to_owned(), shared_v1, PathBuf::from("/a/shared"), vec!["Init".to_owned()], 0),
            ("OnlyA".to_owned(), only_a_h, PathBuf::from("/a/onlya"), vec!["Shared".to_owned()], 0),
            ("OnlyB".to_owned(), only_b_h, PathBuf::from("/b/onlyb"), vec!["Shared".to_owned()], 1),
            ("IndepB".to_owned(), indep_b_h, PathBuf::from("/b/indepb"), vec!["Init".to_owned()], 1),
        ];
        let (accepted, rejected) = filter_consistent_leap_modules(&tc_hashes, &[set_a, set_b], &candidates);
        let accepted_names: Vec<&str> = accepted.iter().map(|(n, _, _)| n.as_str()).collect();
        assert_eq!(accepted_names, vec!["Shared", "OnlyA", "IndepB"]);
        assert_eq!(rejected, vec!["OnlyB".to_owned()]);
    }
}
