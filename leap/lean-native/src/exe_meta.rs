//! Per-module compiler metadata (`ExeMeta`) and verbatim Lean 4.37.0 symbol mangling for
//! standalone direct-LLVM executables (`#![forbid(unsafe_code)]`).
//!
//! Captures all compiler environment decisions that `Lean.IR.Decl` alone drops (`modPkgExt`,
//! `isModule`, ordered `Import` phases, `metaExt`, `builtinInitAttr` vs `regularInitAttr`,
//! `exportAttr`, `externAttr` including empty extern entries and inline patterns, closed terms,
//! and `main`'s return type), and hashes every field into object cache keys.
#![forbid(unsafe_code)]

use lean_rt::images::Images;
use lean_rt::ir::{Ty, decode_head};
use lean_rt::name::to_string as name_string;
use lean_rt::obj::Ref;
use lean_rt::region::module_data;
use lean_rt::view::Str;
use lean_rt::views::{IrDecl, Name, NameView};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::{self, Write};

// ============================================================================
// 1. Verbatim Lean 4.37.0 `Lean/Compiler/NameMangling.lean` & `ModPkgExt.lean`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitPhase {
    All,
    Runtime,
    Comptime,
}

/// An exact component of a Lean `Name` (`Name.str` vs `Name.num`), preserving embedded dots and
/// distinguishing numeric components from digit-only string components.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NameSeg {
    Str(String),
    Num(u64),
}

/// Exact, thread-safe representation of a Lean `Name` (root-to-leaf segments).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExeName(pub Vec<NameSeg>);

impl ExeName {
    /// Extract exact components directly from a Lean `Name` object without dotted-string flattening.
    pub fn from_lean(mut n: Ref<'_, Name>) -> Self {
        let mut rev = Vec::new();
        loop {
            match n.view() {
                NameView::Anonymous => break,
                NameView::Str(x) => {
                    rev.push(NameSeg::Str(x.str().as_str().to_owned()));
                    n = x.pre();
                }
                NameView::Num(x) => {
                    let num = x.i().small().map(|k| k as u64).unwrap_or_else(|| {
                        x.i().big().iter_u64_digits().next().unwrap_or(0)
                    });
                    rev.push(NameSeg::Num(num));
                    n = x.pre();
                }
            }
        }
        rev.reverse();
        Self(rev)
    }

    pub fn from_strs(segs: &[&str]) -> Self {
        Self(segs.iter().map(|s| NameSeg::Str((*s).to_owned())).collect())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_main(&self) -> bool {
        matches!(self.0.as_slice(), [NameSeg::Str(s)] if s == "main")
    }

    /// Port of `LCNF.isBoxedName` (`LCNF/Types.lean:359`).
    pub fn is_boxed(&self) -> bool {
        matches!(self.0.last(), Some(NameSeg::Str(s)) if s == "_boxed")
    }

    /// Whether `self` is in namespace `top` (`top` itself or `top.*`).
    pub fn is_in_namespace(&self, top: &str) -> bool {
        matches!(self.0.first(), Some(NameSeg::Str(s)) if s == top)
    }

    /// Whether `self` equals the simple all-string path `segs`.
    pub fn matches_strs(&self, segs: &[&str]) -> bool {
        self.0.len() == segs.len()
            && self
                .0
                .iter()
                .zip(segs)
                .all(|(a, &b)| matches!(a, NameSeg::Str(s) if s == b))
    }

    /// Whether `self` is a compiler-extracted closed term (`..._closed_<k>`, optionally followed by
    /// macro hygiene `._@.<module>.<hash>._hygCtx._hyg.<k>`).
    pub fn is_closed_term(&self) -> bool {
        for (i, seg) in self.0.iter().enumerate() {
            if let NameSeg::Str(s) = seg
                && let Some(rest) = s.strip_prefix("_closed_")
                && !rest.is_empty()
                && rest.bytes().all(|b| b.is_ascii_digit())
            {
                return match self.0.get(i + 1) {
                    None => true,
                    Some(NameSeg::Str(next)) => next == "_@",
                    _ => false,
                };
            }
        }
        false
    }

    /// Port of `Name.mangle` (`NameMangling.lean:109-128`).
    pub fn mangle(&self, pre: &str) -> String {
        mangle_name_segs(&self.0, pre)
    }

    /// Hash exact segment kinds and contents into a blake3 hasher.
    pub fn hash_into(&self, h: &mut blake3::Hasher) {
        h.update(&(self.0.len() as u64).to_le_bytes());
        for seg in &self.0 {
            match seg {
                NameSeg::Str(s) => {
                    h.update(&[0])
                        .update(&(s.len() as u64).to_le_bytes())
                        .update(s.as_bytes());
                }
                NameSeg::Num(n) => {
                    h.update(&[1]).update(&n.to_le_bytes());
                }
            }
        }
    }
}

impl fmt::Display for ExeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("[anonymous]");
        }
        for (i, seg) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            match seg {
                NameSeg::Str(s) => f.write_str(s)?,
                NameSeg::Num(n) => write!(f, "{n}")?,
            }
        }
        Ok(())
    }
}

fn is_lower_hex_char(c: char) -> bool {
    c.is_ascii_digit() || ('a'..='f').contains(&c)
}

fn check_lower_hex(k: usize, s: &str) -> bool {
    let mut chars = s.chars();
    for _ in 0..k {
        let Some(c) = chars.next() else {
            return false;
        };
        if !is_lower_hex_char(c) {
            return false;
        }
    }
    true
}

fn check_disambiguation(mut s: &str) -> bool {
    loop {
        let mut chars = s.chars();
        let Some(b) = chars.next() else {
            return true;
        };
        let rest = chars.as_str();
        match b {
            '_' => s = rest,
            'x' => return check_lower_hex(2, rest),
            'u' => return check_lower_hex(4, rest),
            'U' => return check_lower_hex(8, rest),
            '0'..='9' => return true,
            _ => return false,
        }
    }
}

/// Port of `String.Internal.mangle` (`NameMangling.lean:28-46`).
pub fn mangle_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for c in s.chars() {
        if c.is_ascii_alphabetic() || c.is_ascii_digit() {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else {
            let n = c as u32;
            if n < 0x100 {
                let _ = write!(out, "_x{n:02x}");
            } else if n < 0x10000 {
                let _ = write!(out, "_u{n:04x}");
            } else {
                let _ = write!(out, "_U{n:08x}");
            }
        }
    }
    out
}

/// Port of `Name.mangleAux` (`NameMangling.lean:109-125`).
pub fn mangle_name_segs(segs: &[NameSeg], pre: &str) -> String {
    let mut out = String::from(pre);
    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            NameSeg::Str(s) => {
                let m = mangle_str(s);
                if idx == 0 {
                    if check_disambiguation(&m) {
                        out.push_str("00");
                    }
                    out.push_str(&m);
                } else {
                    let prev_ends_underscore = matches!(
                        &segs[idx - 1],
                        NameSeg::Str(ps) if ps.ends_with('_')
                    );
                    if prev_ends_underscore || check_disambiguation(&m) {
                        out.push_str("_00");
                    } else {
                        out.push('_');
                    }
                    out.push_str(&m);
                }
            }
            NameSeg::Num(n) => {
                if idx == 0 {
                    let _ = write!(out, "{n}_");
                } else {
                    let _ = write!(out, "_{n}_");
                }
            }
        }
    }
    out
}

/// Port of `Name.mangle` directly on a Lean `Name` object.
pub fn mangle_lean_name(n: Ref<'_, Name>, pre: &str) -> String {
    mangle_name_segs(&ExeName::from_lean(n).0, pre)
}

/// Port of `mkPackageSymbolPrefix` (`NameMangling.lean:168-169`).
pub fn mk_package_symbol_prefix(pkg: Option<&str>) -> String {
    match pkg {
        None => "l_".to_owned(),
        Some(p) => format!("lp_{}_", mangle_str(p)),
    }
}

/// Port of `mkModuleInitializationFunctionName` (`NameMangling.lean:155-166`).
pub fn mk_module_init_fn(module_name: &ExeName, pkg: Option<&str>, phase: InitPhase) -> String {
    let phase_pre = match phase {
        InitPhase::All => "",
        InitPhase::Runtime => "runtime_",
        InitPhase::Comptime => "meta_",
    };
    let stem_pre = match pkg {
        None => String::new(),
        Some(p) => format!("{}_", mangle_str(p)),
    };
    format!("{phase_pre}initialize_{}", module_name.mangle(&stem_pre))
}

/// Port of `EmitC.toCName` (`EmitC.lean:243-250`) + `getSymbolStem` (`ModPkgExt.lean:64-69`).
pub fn to_c_name(decl_name: &ExeName, export_sym: Option<&str>, pkg: Option<&str>) -> String {
    if let Some(sym) = export_sym {
        return sym.to_owned();
    }
    if decl_name.is_main() {
        return "_lean_main".to_owned();
    }
    decl_name.mangle(&mk_package_symbol_prefix(pkg))
}

// ============================================================================
// 2. Complete Per-Module Compiler Metadata (`ExeMeta`) & Global `ExeWorld`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExeImport {
    pub module: ExeName,
    pub pkg: Option<String>,
    pub is_meta: bool,
    pub is_exported: bool,
    pub is_all: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternEntryKind {
    Standard(String),
    Inline(String),
    Adhoc,
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitEntry {
    pub decl: ExeName,
    pub init_fn: Option<ExeName>,
    pub is_builtin: bool,
}

#[derive(Clone, Debug)]
pub struct CExternSig {
    pub kind: ExternEntryKind,
    pub params: Vec<Ty>,
    pub ret: Ty,
}

/// Global compiler decisions shared across all modules of an executable build.
#[derive(Clone, Debug, Default)]
pub struct ExeWorld {
    /// Total IR parameter arity of every known declaration (for `Pap` emission).
    pub arities: FxHashMap<ExeName, usize>,
    /// Exact IR `(params, ret)` signature of every known declaration (for void/erased filtering).
    pub decl_sigs: FxHashMap<ExeName, (Vec<Ty>, Ty)>,
    /// Owning package (`modPkgExt`) of every known declaration (for `getSymbolStem`).
    pub decl_pkg: FxHashMap<ExeName, Option<String>>,
    /// Owning module name of every known declaration (for stock core archive dispatch).
    pub decl_module: FxHashMap<ExeName, ExeName>,
    /// `@[export]` C symbol of every exported declaration across all modules.
    pub decl_export: FxHashMap<ExeName, String>,
    /// Lean names of declarations backed by C extern entries (including empty/inline externs).
    pub c_externs: FxHashMap<ExeName, CExternSig>,
    /// All known nullary declarations (`params.isEmpty()`) and their IR return type.
    pub nullary_types: FxHashMap<ExeName, Ty>,
    /// Set of declarations that are compiler-extracted closed terms (lazy once cells).
    pub closed_terms: FxHashSet<ExeName>,
    /// Package of every known module (`modPkgExt`).
    pub module_pkgs: FxHashMap<ExeName, Option<String>>,
    /// Whether each known module uses the module system (`ModuleData.isModule`).
    pub module_is_module: FxHashMap<ExeName, bool>,
    /// Modules supplied by stock prebuilt core archives (`libInit.a`/`libStd.a`/`libLean.a`/`libLake.a`),
    /// called via stock C ABI (`ccc` + `zeroext`) instead of internal `@t_*` entries.
    pub stock_core_modules: FxHashSet<ExeName>,
}

impl ExeWorld {
    /// Compute the canonical C-ABI symbol name (`EmitC.toCName`) for `decl_name`.
    pub fn c_name(&self, decl_name: &ExeName) -> String {
        let export = self.decl_export.get(decl_name).map(String::as_str);
        let pkg = self.decl_pkg.get(decl_name).and_then(|p| p.as_deref());
        to_c_name(decl_name, export, pkg)
    }

    /// Whether `decl_name` is defined in a module linked from stock's prebuilt core archives.
    pub fn is_stock_core_decl(&self, decl_name: &ExeName) -> bool {
        self.decl_module
            .get(decl_name)
            .is_some_and(|m| self.stock_core_modules.contains(m))
    }

    /// Hash world-level ABI decisions referenced by a module into its object cache key.
    pub fn hash_global_abi(&self, h: &mut blake3::Hasher) {
        let mut stock_mods: Vec<&ExeName> = self.stock_core_modules.iter().collect();
        stock_mods.sort();
        h.update(&(stock_mods.len() as u64).to_le_bytes());
        for m in stock_mods {
            m.hash_into(h);
        }
        let mut exports: Vec<(&ExeName, &str)> = self
            .decl_export
            .iter()
            .map(|(k, v)| (k, v.as_str()))
            .collect();
        exports.sort();
        h.update(&(exports.len() as u64).to_le_bytes());
        for (k, v) in exports {
            k.hash_into(h);
            h.update(&(v.len() as u64).to_le_bytes()).update(v.as_bytes());
        }
    }
}

/// Complete per-module metadata record required to emit standalone LLVM IR matching stock `EmitC`.
pub struct ExeModuleInfo<'a> {
    pub module_name: ExeName,
    pub pkg: Option<String>,
    pub is_module: bool,
    pub uses_lean_pkg: bool,
    /// Direct imports in header order, with phase flags and package IDs.
    pub imports: Vec<ExeImport>,
    /// All IR declarations of this module in declaration order.
    pub decls: Vec<Ref<'a, IrDecl>>,
    /// Declarations tagged with `Lean.metaExt` (`isMarkedMeta`).
    pub meta_decls: FxHashSet<ExeName>,
    /// `builtinInitAttr` and `regularInitAttr` entries in this module.
    pub inits: Vec<InitEntry>,
    /// `@[export]` entries `(lean_decl_name, c_export_symbol)` in this module.
    pub exports: Vec<(ExeName, String)>,
    /// Local declarations that are compiler-extracted closed terms (lazy once cells).
    pub closed_terms: FxHashSet<ExeName>,
    /// If this module defines `main`: `(arity, returns_uint32)` where `arity` is 1 or 2.
    pub main_info: Option<(u32, bool)>,
    /// Fingerprint of the source `.ir` + `.olean` parts backing this module.
    pub fingerprint: [u8; 32],
}

impl ExeModuleInfo<'_> {
    /// Hash every metadata decision of this module into the object cache key.
    pub fn hash_meta(&self, h: &mut blake3::Hasher) {
        self.module_name.hash_into(h);
        if let Some(pkg) = &self.pkg {
            h.update(&[1]).update(pkg.as_bytes()).update(b"\0");
        } else {
            h.update(&[0]);
        }
        h.update(&[self.is_module as u8, self.uses_lean_pkg as u8]);
        h.update(&self.fingerprint);
        h.update(&(self.imports.len() as u64).to_le_bytes());
        for imp in &self.imports {
            imp.module.hash_into(h);
            if let Some(p) = &imp.pkg {
                h.update(&[1]).update(p.as_bytes()).update(b"\0");
            } else {
                h.update(&[0]);
            }
            h.update(&[imp.is_meta as u8, imp.is_exported as u8, imp.is_all as u8]);
        }
        let mut metas: Vec<&ExeName> = self.meta_decls.iter().collect();
        metas.sort();
        h.update(&(metas.len() as u64).to_le_bytes());
        for m in metas {
            m.hash_into(h);
        }
        h.update(&(self.inits.len() as u64).to_le_bytes());
        for init in &self.inits {
            init.decl.hash_into(h);
            if let Some(f) = &init.init_fn {
                h.update(&[1]);
                f.hash_into(h);
            } else {
                h.update(&[0]);
            }
            h.update(&[init.is_builtin as u8]);
        }
        h.update(&(self.exports.len() as u64).to_le_bytes());
        for (d, s) in &self.exports {
            d.hash_into(h);
            h.update(s.as_bytes()).update(b"\0");
        }
        let mut closed: Vec<&ExeName> = self.closed_terms.iter().collect();
        closed.sort();
        h.update(&(closed.len() as u64).to_le_bytes());
        for c in closed {
            c.hash_into(h);
        }
        match self.main_info {
            None => h.update(&[0]),
            Some((arity, ret_u32)) => h.update(&[1, arity as u8, ret_u32 as u8]),
        };
    }
}

// ============================================================================
// 3. Environment Extension Extraction from `lean_rt::images::Images`
// ============================================================================

/// Read `Lean.modPkgExt` (`Array (Option String)`) from a `ModuleData` root.
/// In Lean 4.37 (`Lean/Compiler/ModPkgExt.lean`), `modPkgExt` is a private extension in a `module`
/// file (`_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt`); older builds use `Lean.modPkgExt`.
pub fn read_mod_pkg(root: Ref<'_>) -> Option<String> {
    let es = Images::entries(root, "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt")
        .or_else(|| Images::entries(root, "Lean.modPkgExt"))?;
    if es.array_size() == 0 {
        return None;
    }
    let opt = es.array_get(0);
    if opt.is_scalar() || opt.tag() == 0 {
        return None;
    }
    let s = opt.field(0);
    let Ok(st) = s.downcast::<Str>() else {
        return None;
    };
    let text = st.as_str();
    (!text.is_empty()).then(|| text.to_owned())
}

/// Read `(line, column)` declaration start positions from `Lean.declRangeExt` (`MapDeclarationExtension DeclarationRanges`).
fn read_decl_positions(root: Ref<'_>, out: &mut FxHashMap<ExeName, (usize, usize)>) {
    let Some(es) = Images::entries(root, "Lean.declRangeExt") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl_n) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let ranges = entry.field(1);
        if ranges.is_scalar() {
            continue;
        }
        let range = ranges.field(0);
        if range.is_scalar() {
            continue;
        }
        let pos = range.field(0);
        if pos.is_scalar() {
            continue;
        }
        let line_obj = pos.field(0);
        let col_obj = pos.field(1);
        if line_obj.is_scalar() && col_obj.is_scalar() {
            out.entry(ExeName::from_lean(decl_n))
                .or_insert((line_obj.unbox(), col_obj.unbox()));
        }
    }
}

/// Read `ModuleData.isModule` (scalar byte 0 after the 7 object fields of `ModuleData`).
pub fn read_is_module(root: Ref<'_>) -> bool {
    root.scalars().first().copied().unwrap_or(0) != 0
}

/// Read `ModuleData.imports` preserving header order and `importAll`/`isExported`/`isMeta` flags.
pub fn read_imports(
    root: Ref<'_>,
    known: &FxHashSet<ExeName>,
    module_pkgs: &FxHashMap<ExeName, Option<String>>,
) -> Vec<ExeImport> {
    let imps = root.field(module_data::IMPORTS);
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    for i in 0..imps.array_size() {
        let imp = imps.array_get(i);
        let Ok(n) = imp.field(0).downcast::<Name>() else {
            continue;
        };
        let module = ExeName::from_lean(n);
        if !known.contains(&module) {
            continue;
        }
        let sc = imp.scalars();
        let import_all = sc.first().copied().unwrap_or(0) != 0;
        let is_exported = sc.get(1).copied().unwrap_or(1) != 0;
        let is_meta = sc.get(2).copied().unwrap_or(0) != 0;
        if seen.insert((module.clone(), is_meta)) {
            let pkg = module_pkgs.get(&module).and_then(|p| p.clone());
            out.push(ExeImport {
                module,
                pkg,
                is_meta,
                is_exported,
                is_all: import_all,
            });
        }
    }
    out
}

pub fn read_init_attr(root: Ref<'_>, ext: &str, is_builtin: bool, out: &mut Vec<InitEntry>) {
    let Some(es) = Images::entries(root, ext) else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let init_val = entry.field(1);
        let init_opt = if init_val.is_scalar() {
            None
        } else {
            init_val
                .downcast::<Name>()
                .ok()
                .map(ExeName::from_lean)
                .filter(|n| !n.is_empty())
        };
        out.push(InitEntry {
            decl: ExeName::from_lean(decl),
            init_fn: init_opt,
            is_builtin,
        });
    }
}

pub fn read_export_attr(root: Ref<'_>) -> Vec<(ExeName, String)> {
    let Some(es) = Images::entries(root, "Lean.exportAttr") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        if let (Ok(decl), Ok(sym)) = (
            entry.field(0).downcast::<Name>(),
            entry.field(1).downcast::<Name>(),
        ) {
            out.push((ExeName::from_lean(decl), name_string(sym)));
        }
    }
    out
}

pub fn read_meta_ext(root: Ref<'_>, out: &mut FxHashSet<ExeName>) {
    // Match `EmitC.lean:1051` (`isMarkedMeta`): ONLY `metaExt` (never `declMetaExt`, which is a
    // superset containing runtime declarations transitively used by `meta` code).
    for ext_name in [
        "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
        "Lean.metaExt",
    ] {
        let Some(es) = Images::entries(root, ext_name) else {
            continue;
        };
        for i in 0..es.array_size() {
            let entry = es.array_get(i);
            if let Ok(n) = entry.downcast::<Name>() {
                out.insert(ExeName::from_lean(n));
            }
        }
    }
}

/// Decode `Lean.ExternAttrData` from `Lean.externAttr` entries (`(declName, { entries : List ExternEntry })`),
/// taking the **first** entry whose backend is `all` or `c` (`ExternAttr.lean:getExternEntryForAux`).
pub fn read_extern_attr(root: Ref<'_>, out: &mut FxHashMap<ExeName, ExternEntryKind>) {
    let Some(es) = Images::entries(root, "Lean.externAttr") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl_n) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let mut list = entry.field(1);
        let mut chosen: Option<ExternEntryKind> = None;
        while !list.is_scalar() && list.tag() == 1 {
            let item = list.field(0);
            list = list.field(1);
            if item.is_scalar() {
                // Tag 3 = `ExternEntry.opaque` (0 fields, backend `all`)
                if item.unbox() == 3 {
                    chosen = Some(ExternEntryKind::Opaque);
                    break;
                }
                continue;
            }
            match item.tag() {
                0 => {
                    // adhoc (backend : Name)
                    if let Ok(b) = item.field(0).downcast::<Name>() {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Adhoc);
                            break;
                        }
                    }
                }
                1 => {
                    // inline (backend : Name) (pattern : String)
                    if let (Ok(b), Ok(pat)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Inline(pat.as_str().to_owned()));
                            break;
                        }
                    }
                }
                2 => {
                    // standard (backend : Name) (fn : String)
                    if let (Ok(b), Ok(fn_s)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Standard(fn_s.as_str().to_owned()));
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
        // No entry matching `all` or `c` behaves like `ExternEntry.opaque` (`EmitC.lean`:
        // `| some .opaque | none` emits an ordinary Lean call).
        let kind = chosen.unwrap_or(ExternEntryKind::Opaque);
        out.insert(ExeName::from_lean(decl_n), kind);
    }
}

/// Detect whether `main` in the root module returns `IO UInt32`.
pub fn main_returns_uint32(images: &Images, mod_idx: usize) -> bool {
    let Ok(parts) = images.olean(mod_idx) else {
        return false;
    };
    for part in parts {
        let root = part.root();
        let names = root.field(module_data::CONST_NAMES);
        let consts = root.field(module_data::CONSTANTS);
        let n = names.array_size().min(consts.array_size());
        for i in 0..n {
            if let Ok(nm) = names.array_get(i).downcast::<Name>()
                && ExeName::from_lean(nm).is_main()
            {
                let ci = consts.array_get(i);
                let Some(ci_fields) = ci.ctor_fields() else {
                    return false;
                };
                let Some(val) = ci_fields.first() else {
                    return false;
                };
                let Some(val_fields) = val.ctor_fields() else {
                    return false;
                };
                let Some(cval) = val_fields.first() else {
                    return false;
                };
                let Some(cval_fields) = cval.ctor_fields() else {
                    return false;
                };
                if cval_fields.len() < 3 {
                    return false;
                }
                let mut ty = cval_fields[2];
                while !ty.is_scalar() && ty.tag() == 7 {
                    ty = ty.field(2);
                }
                if !ty.is_scalar() && ty.tag() == 5 {
                    let arg = ty.field(1);
                    if !arg.is_scalar()
                        && arg.tag() == 4
                        && let Ok(an) = arg.field(0).downcast::<Name>()
                    {
                        return ExeName::from_lean(an).matches_strs(&["UInt32"]);
                    }
                }
                return false;
            }
        }
    }
    false
}

/// Extract the full `ExeWorld` and ordered `Vec<ExeModuleInfo>` from loaded `Images`.
pub fn extract_exe_program<'a>(
    images: &'a Images,
    root_mod: &ExeName,
) -> (ExeWorld, Vec<ExeModuleInfo<'a>>) {
    let mut world = ExeWorld::default();
    let mut known_modules: FxHashSet<ExeName> = FxHashSet::default();
    let mut all_extern_attrs: FxHashMap<ExeName, ExternEntryKind> = FxHashMap::default();

    // Pass 1: discover modules, packages, `isModule`, exports, extern attrs, and IR heads.
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = ExeName::from_lean(images.module_name(idx));
        known_modules.insert(mname.clone());

        let mut pkg = read_mod_pkg(m.ir.root());
        let mut is_mod = read_is_module(m.ir.root());
        let mut scan_root = |root: Ref<'_>| {
            if pkg.is_none() {
                pkg = read_mod_pkg(root);
            }
            if !is_mod {
                is_mod = read_is_module(root);
            }
            for (d, s) in read_export_attr(root) {
                world.decl_export.insert(d, s);
            }
            read_extern_attr(root, &mut all_extern_attrs);
        };
        scan_root(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                scan_root(part.root());
            }
        }
        world.module_pkgs.insert(mname.clone(), pkg.clone());
        world.module_is_module.insert(mname.clone(), is_mod);

        if let Some(arr) = Images::ir_decls(m) {
            for d in arr.iter() {
                let head = decode_head(d);
                let fname = ExeName::from_lean(head.name());
                let ptys: Vec<Ty> = head.params.iter().map(|p| p.ty).collect();
                world.arities.insert(fname.clone(), ptys.len());
                world.decl_sigs.insert(fname.clone(), (ptys.clone(), head.ret));
                world.decl_pkg.insert(fname.clone(), pkg.clone());
                world.decl_module.insert(fname.clone(), mname.clone());
                if ptys.is_empty() {
                    world.nullary_types.insert(fname.clone(), head.ret);
                    if fname.is_closed_term() {
                        world.closed_terms.insert(fname.clone());
                    }
                }
                if let Some(syms) = head.ext {
                    let sym_opt = syms.into_iter().next();
                    let kind = match (all_extern_attrs.get(&fname).cloned(), sym_opt) {
                        (Some(ExternEntryKind::Adhoc), Some(c_sym)) => ExternEntryKind::Standard(c_sym),
                        (Some(k), _) => k,
                        (None, Some(c_sym)) => ExternEntryKind::Standard(c_sym),
                        (None, None) => ExternEntryKind::Opaque,
                    };
                    world.c_externs.insert(
                        fname,
                        CExternSig {
                            kind,
                            params: ptys,
                            ret: head.ret,
                        },
                    );
                }
            }
        }
    }

    // Reconcile extern attrs that had empty entries (`IR/ToIR.lean:198-205`) and were omitted from IR.
    for (fname, kind) in &all_extern_attrs {
        if !world.c_externs.contains_key(fname) {
            let (ptys, ret) = world
                .decl_sigs
                .get(fname)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), Ty::Object));
            world.c_externs.insert(
                fname.clone(),
                CExternSig {
                    kind: kind.clone(),
                    params: ptys,
                    ret,
                },
            );
        }
    }

    // Pass 2: assemble complete per-module `ExeModuleInfo` records.
    let mut infos = Vec::with_capacity(images.modules().len());
    let mut mod_uses_lean: FxHashMap<ExeName, bool> = FxHashMap::default();
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = ExeName::from_lean(images.module_name(idx));
        let pkg = world.module_pkgs.get(&mname).and_then(|p| p.clone());
        let is_module = world.module_is_module.get(&mname).copied().unwrap_or(false);
        let decls: Vec<Ref<'a, IrDecl>> = Images::ir_decls(m)
            .map(|a| a.iter().collect())
            .unwrap_or_default();

        // Merge imports across all `.olean` parts and `.ir`, preserving header order and keeping
        // runtime (`is_meta == false`) precedence when a module appears in both phases.
        let mut imports: Vec<ExeImport> = Vec::new();
        let mut imp_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
        let mut merge_imports = |root: Ref<'_>| {
            for imp in read_imports(root, &known_modules, &world.module_pkgs) {
                if let Some(&pos) = imp_idx.get(&imp.module) {
                    if !imp.is_meta {
                        imports[pos].is_meta = false;
                    }
                    imports[pos].is_exported |= imp.is_exported;
                    imports[pos].is_all |= imp.is_all;
                } else {
                    imp_idx.insert(imp.module.clone(), imports.len());
                    imports.push(imp);
                }
            }
        };
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                merge_imports(part.root());
            }
        }
        merge_imports(m.ir.root());

        // Match `EmitC.lean:1029` (`usesModuleFrom env `Lean`): ignore comptime-only (`meta`) imports.
        let uses_lean_pkg = imports.iter().any(|imp| {
            !imp.is_meta
                && (imp.module.is_in_namespace("Lean")
                    || mod_uses_lean.get(&imp.module).copied().unwrap_or(false))
        });
        mod_uses_lean.insert(mname.clone(), uses_lean_pkg);

        let mut builtin_inits = Vec::new();
        let mut regular_inits = Vec::new();
        let mut seen_inits = FxHashSet::default();
        let mut decl_positions: FxHashMap<ExeName, (usize, usize)> = FxHashMap::default();
        let mut exports = Vec::new();
        let mut seen_exports = FxHashSet::default();
        let mut meta_decls = FxHashSet::default();
        let mut collect = |root: Ref<'_>| {
            let mut btmp = Vec::new();
            read_init_attr(root, "Lean.builtinInitAttr", true, &mut btmp);
            for item in btmp {
                if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                    builtin_inits.push(item);
                }
            }
            let mut rtmp = Vec::new();
            read_init_attr(root, "Lean.regularInitAttr", false, &mut rtmp);
            for item in rtmp {
                if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                    regular_inits.push(item);
                }
            }
            read_decl_positions(root, &mut decl_positions);
            for item in read_export_attr(root) {
                if seen_exports.insert(item.clone()) {
                    exports.push(item);
                }
            }
            read_meta_ext(root, &mut meta_decls);
        };
        collect(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                collect(part.root());
            }
        }
        // Both `builtinInitAttr` and `regularInitAttr` set `preserveOrder := true` (`InitAttr.lean:69`),
        // so each list is already in exact declaration order. Merge them by source position from
        // `Lean.declRangeExt` so mixed `builtin_initialize` and `initialize` blocks run in the same
        // source order as stock's `EmitC` (`declOrderExt`). Where a position is missing or two are
        // equal, the builtin hook goes first.
        let mut inits = Vec::with_capacity(builtin_inits.len() + regular_inits.len());
        let (mut bi, mut ri) = (0usize, 0usize);
        while bi < builtin_inits.len() && ri < regular_inits.len() {
            let bpos = decl_positions.get(&builtin_inits[bi].decl);
            let rpos = decl_positions.get(&regular_inits[ri].decl);
            let take_regular = matches!((bpos, rpos), (Some(bp), Some(rp)) if rp < bp);
            if take_regular {
                inits.push(regular_inits[ri].clone());
                ri += 1;
            } else {
                inits.push(builtin_inits[bi].clone());
                bi += 1;
            }
        }
        inits.extend(builtin_inits.into_iter().skip(bi));
        inits.extend(regular_inits.into_iter().skip(ri));

        let mut closed_terms = FxHashSet::default();
        for &d in &decls {
            let head = decode_head(d);
            if head.ext.is_none() && head.params.is_empty() {
                let fname = ExeName::from_lean(head.name());
                if fname.is_closed_term() {
                    closed_terms.insert(fname);
                }
            }
        }

        let main_info = if mname == *root_mod {
            let main_arity = decls
                .iter()
                .find_map(|&d| {
                    let h = decode_head(d);
                    (h.ext.is_none() && ExeName::from_lean(h.name()).is_main())
                        .then_some(h.params.len() as u32)
                })
                .expect("root module must define `main`");
            let ret_u32 = main_returns_uint32(images, idx);
            Some((main_arity, ret_u32))
        } else {
            None
        };

        let mut fp = blake3::Hasher::new();
        fp.update(&m.ir.fingerprint);
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                fp.update(&part.fingerprint);
            }
        }

        infos.push(ExeModuleInfo {
            module_name: mname,
            pkg,
            is_module,
            uses_lean_pkg,
            imports,
            decls,
            meta_decls,
            inits,
            exports,
            closed_terms,
            main_info,
            fingerprint: *fp.finalize().as_bytes(),
        });
    }

    (world, infos)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stock_name_mangling_matches_lean_4_37() {
        assert_eq!(mangle_str("foo_bar"), "foo__bar");
        assert_eq!(mangle_str("foo'"), "foo_x27");
        assert_eq!(
            ExeName::from_strs(&["Init", "Prelude"]).mangle("initialize_"),
            "initialize_Init_Prelude"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::All),
            "initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::Runtime),
            "runtime_initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::Comptime),
            "meta_initialize_cedar_Cedar_Main"
        );
        assert_eq!(to_c_name(&ExeName::from_strs(&["main"]), None, None), "_lean_main");
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "bar"]), Some("my_c_export"), Some("pkg")),
            "my_c_export"
        );
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "bar"]), None, Some("my_pkg")),
            "lp_my__pkg_Foo_bar"
        );
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "_boxed"]), None, None),
            "l_Foo___boxed"
        );
        // Embedded dots and string-vs-numeric segments stay distinct (exact `Name.mangleAux`).
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Rat", "term_/._"]), None, None),
            "l_Rat_term___x2f_x2e__"
        );
        assert_ne!(
            to_c_name(&ExeName::from_strs(&["a", "b.c"]), None, None),
            to_c_name(&ExeName::from_strs(&["a", "b", "c"]), None, None)
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("_private".into()),
                    NameSeg::Str("Init".into()),
                    NameSeg::Num(0),
                    NameSeg::Str("foo".into()),
                ]),
                None,
                None,
            ),
            "l___private_Init_0__foo"
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("a".into()),
                    NameSeg::Str("0".into()),
                ]),
                None,
                None,
            ),
            "l_a_000"
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("a".into()),
                    NameSeg::Num(0),
                ]),
                None,
                None,
            ),
            "l_a_0_"
        );
    }
}
