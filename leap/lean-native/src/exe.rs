//! Direct `Lean.IR -> LLVM IR` emitter for standalone native executables (`#![forbid(unsafe_code)]`).
//!
//! Translates `lean_rt::ir` declarations directly into standalone LLVM IR targeting stock Lean 4.37's
//! `lean.h` ABI and prebuilt core archives (`libInit.a`, `libStd.a`, `libLean.a`, `libLake.a`,
//! `libleanrt.a`, `libleancpp.a`):
//! - Intra-compiled Lean calls use fast `@t_<mangled>` entries (`ccc` for register-fit arities,
//!   `tailcc` for wide arities with AArch64 even stack-arg padding and `@leap.exe.tshim.N`).
//! - Calls into stock prebuilt core archives, C `@[extern]`s, `@[export]`s, module initializers,
//!   and closure entries use stock's C ABI (`ccc` with `zeroext` on `uint8_t`/`uint16_t`/`bool`,
//!   `dso_local`, and `nounwind uwtable` matching stock `leanc` C mode).
//! - Allocation, deallocation, sticky RC (`LEAN_RC_STICKY`, `LEAN_RC_INC_MAX`), once cells,
//!   static simple ground terms, `initialize_*`, and `main`/`run_main` match stock Lean 4.37
//!   `lean.h`, `SimpleGroundExpr.lean`, and `EmitC.lean`.
#![forbid(unsafe_code)]

use crate::exe_lean_h::emit_lean_h_inline;
use lean_rt::ir::*;
use lean_rt::layout;
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use lean_rt::views::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::fmt::Write;

pub(crate) const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// Lean 4.37 `lean.h:671-705` inline increment threshold (larger counts call `lean_inc_ref_huge_n`).
const LEAN_RC_INC_MAX: u32 = 0x1_0000;

/// Lean 4.37 `lean.h:642`: `INT_MIN + 0x10000000` (`0x9000_0000` as u32 / `-1879048192` as i32).
const LEAN_RC_STICKY_I32: i32 = i32::MIN + 0x1000_0000;

pub use crate::exe_meta::{
    CExternSig, ExeImport, ExeModuleInfo, ExeName, ExeWorld, ExternEntryKind, InitEntry, InitPhase,
    NameSeg, mk_module_init_fn, to_c_name,
};

/// Internal function symbol for direct calls between compiled modules.
pub fn fn_sym(name: &ExeName) -> String {
    format!("@t_{}", name.mangle(""))
}

/// Strictly private (`internal`) closure adapter symbol for non-boxed/extern closure targets.
pub fn private_ccc_sym(name: &ExeName) -> String {
    format!("@c_{}", name.mangle(""))
}

/// Public C-ABI symbol matching stock `EmitC.toCName` (`@[export]`, `_lean_main`, `l_*` / `lp_<pkg>_*`).
pub fn public_c_sym(world: &ExeWorld, name: &ExeName) -> String {
    format!("@{}", world.c_name(name))
}

/// Module initializer C symbol matching stock `mkModuleInitializationFunctionName`.
pub fn init_fn_sym(module_name: &ExeName, pkg: Option<&str>, phase: InitPhase) -> String {
    format!("@{}", mk_module_init_fn(module_name, pkg, phase))
}

fn c_abi_align(ty: &Ty) -> usize {
    match ty {
        Ty::U8 => 1,
        Ty::U16 => 2,
        Ty::U32 | Ty::Float32 => 4,
        _ => 8,
    }
}

fn scalar_ll_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 | Ty::Float32 => "i32",
        _ => "i64",
    }
}

fn c_abi_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 => "i32",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "i64",
    }
}

/// Return type with C-ABI `zeroext` attribute for narrow unsigned types (`uint8_t`, `uint16_t`, `bool`).
fn c_abi_ret_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "zeroext i8",
        Ty::U16 => "zeroext i16",
        Ty::U32 => "i32",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "i64",
    }
}

/// Parameter type with C-ABI `zeroext` attribute for narrow unsigned types (`uint8_t`, `uint16_t`, `bool`).
fn c_abi_param_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8 zeroext",
        Ty::U16 => "i16 zeroext",
        Ty::U32 => "i32",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "i64",
    }
}

fn once_cold_fn(ty: &Ty) -> (&'static str, &'static str, &'static str) {
    match ty {
        Ty::U8 => ("@lean_uint8_once_cold", "i8", "zeroext i8"),
        Ty::U16 => ("@lean_uint16_once_cold", "i16", "zeroext i16"),
        Ty::U32 => ("@lean_uint32_once_cold", "i32", "i32"),
        Ty::U64 => ("@lean_uint64_once_cold", "i64", "i64"),
        Ty::USize => ("@lean_usize_once_cold", "i64", "i64"),
        Ty::Float32 => ("@lean_float32_once_cold", "float", "float"),
        Ty::Float => ("@lean_float_once_cold", "double", "double"),
        _ => ("@lean_obj_once_cold", "i64", "i64"),
    }
}

/// Whether `callee`'s public C-ABI entry `@<world.c_name(callee)>` directly conforms to Lean's
/// boxed closure calling convention (`ccc` taking `arity` `i64` words for `arity <= 16`, or
/// `ptr %_args` for `arity > 16`).
fn public_c_is_closure_compatible(world: &ExeWorld, callee: &ExeName, arity: usize) -> bool {
    if world.has_c_extern(callee) {
        return false;
    }
    if world.is_stock_core_decl(callee) {
        return true;
    }
    if arity > 16 && !callee.is_boxed() {
        return false;
    }
    if let Some((ptys, ret)) = world.decl_sig(callee) {
        if ptys.len() != arity {
            return false;
        }
        let all_i64_params = ptys
            .iter()
            .all(|t| !matches!(t, Ty::Void | Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32));
        let i64_ret = !matches!(ret, Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32);
        return all_i64_params && i64_ret;
    }
    arity <= 16
}

fn exe_fn_cc(nparams: usize) -> &'static str {
    let reg_limit = if cfg!(target_arch = "aarch64") { 8 } else { 6 };
    if nparams > reg_limit { "tailcc " } else { "" }
}

fn exe_tail_padded(nparams: usize) -> bool {
    cfg!(target_arch = "aarch64") && nparams > 8 && (nparams - 8) % 2 == 1
}

fn exe_tail_shimmed(nparams: usize) -> bool {
    cfg!(target_arch = "aarch64") && nparams > 8
}

/// LLVM return type for an internal `@t_*` function. Non-wide functions (`1 <= nparams <= 6`)
/// use their exact scalar LLVM type (`i8`/`i16`/`i32`/`float`/`double`) so LLVM's `TailCallElim`
/// can turn associative accumulator recursion (e.g. `1 + check l + check r` returning `UInt32`)
/// into a loop without `trunc`/`zext` wrappers hiding the recurrence. Nullary init thunks and
/// wide `tailcc` functions (`nparams > 6`) keep uniform `i64`.
fn exe_fn_ret_ty(nparams: usize, ret: &Ty) -> &'static str {
    if nparams == 0 || nparams > 6 {
        return "i64";
    }
    c_abi_ty(ret)
}

fn tail_shim_def(words: usize) -> String {
    let params: String = (0..words).map(|i| format!(", i64 %a{i}")).collect();
    let args: String = (0..words)
        .map(|i| format!("i64 %a{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "define linkonce_odr dso_local hidden i64 @leap.exe.tshim.{words}(ptr %f{params}) noinline nounwind uwtable \"probe-stack\"=\"inline-asm\" {{\n  %r = notail call tailcc i64 %f({args})\n  ret i64 %r\n}}\n"
    )
}

fn bytes_lit(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len());
    for &c in b {
        if (c.is_ascii_graphic() && c != b'"' && c != b'\\') || c == b' ' {
            s.push(c as char);
        } else {
            let _ = write!(s, "\\{c:02X}");
        }
    }
    s
}

#[derive(Default)]
struct Callees {
    names: Vec<ExeName>,
    by_name: NameMap<u32>,
}

impl Resolve for Callees {
    fn fun(&mut self, name: Ref<'_, Name>) -> u32 {
        if let Some(&k) = self.by_name.get(&NameRef(name)) {
            return k;
        }
        let k = self.names.len() as u32;
        let owned = name.to_owned();
        self.names.push(ExeName::from_lean(name));
        self.by_name.insert(NameKey::from_owned(owned), k);
        k
    }
}

struct ModuleEmitter<'a> {
    world: &'a ExeWorld,
    defined_fns: FxHashSet<ExeName>,
    local_ret_tys: FxHashMap<ExeName, Ty>,
    defined_globals: FxHashMap<ExeName, Ty>,
    local_closed_terms: FxHashMap<ExeName, Ty>,
    static_ground: FxHashMap<ExeName, String>,
    extern_fn_decls: BTreeSet<(ExeName, usize)>,
    extern_public_c_decls: BTreeSet<String>,
    extern_global_decls: BTreeSet<(String, &'static str)>,
    extern_c_decls: FxHashMap<String, String>,
    private_ccc_wrappers: BTreeSet<(ExeName, usize, bool)>,
    str_lits: Vec<String>,
    str_map: FxHashMap<String, usize>,
    nat_lits: Vec<String>,
    nat_map: FxHashMap<String, usize>,
    static_paps: Vec<(ExeName, usize, String)>,
    static_pap_map: FxHashMap<(ExeName, usize), usize>,
    shims: BTreeSet<usize>,
}

impl<'a> ModuleEmitter<'a> {
    fn new(world: &'a ExeWorld) -> Self {
        Self {
            world,
            defined_fns: FxHashSet::default(),
            local_ret_tys: FxHashMap::default(),
            defined_globals: FxHashMap::default(),
            local_closed_terms: FxHashMap::default(),
            static_ground: FxHashMap::default(),
            extern_fn_decls: BTreeSet::new(),
            extern_public_c_decls: BTreeSet::new(),
            extern_global_decls: BTreeSet::new(),
            extern_c_decls: FxHashMap::default(),
            private_ccc_wrappers: BTreeSet::new(),
            str_lits: Vec::new(),
            str_map: FxHashMap::default(),
            nat_lits: Vec::new(),
            nat_map: FxHashMap::default(),
            static_paps: Vec::new(),
            static_pap_map: FxHashMap::default(),
            shims: BTreeSet::new(),
        }
    }

    fn intern_str(&mut self, s: &str) -> usize {
        if let Some(&id) = self.str_map.get(s) {
            return id;
        }
        let id = self.str_lits.len();
        self.str_lits.push(s.to_owned());
        self.str_map.insert(s.to_owned(), id);
        id
    }

    fn intern_nat(&mut self, dec: &str) -> usize {
        if let Some(&id) = self.nat_map.get(dec) {
            return id;
        }
        let id = self.nat_lits.len();
        self.nat_lits.push(dec.to_owned());
        self.nat_map.insert(dec.to_owned(), id);
        id
    }

    fn fn_ret_ty(&self, name: &ExeName) -> Ty {
        self.local_ret_tys
            .get(name)
            .copied()
            .or_else(|| self.world.decl_sig(name).map(|(_, r)| r))
            .unwrap_or(Ty::Object)
    }

    fn declare_c(&mut self, sym: &str, decl: &str) {
        self.extern_c_decls.entry(sym.to_owned()).or_insert_with(|| {
            if decl.ends_with("nounwind") {
                decl.to_owned()
            } else {
                format!("{decl} nounwind")
            }
        });
    }

    /// Resolve the `ccc` function symbol to place inside a `lean_closure_object` for `callee`.
    fn resolve_closure_sym(&mut self, callee: &ExeName, arity: usize) -> String {
        if public_c_is_closure_compatible(self.world, callee, arity) {
            let sym = public_c_sym(self.world, callee);
            if !self.defined_fns.contains(callee) {
                self.extern_public_c_decls.insert(sym.clone());
            }
            sym
        } else {
            let is_lean_tail = !self.world.has_c_extern(callee)
                && !self.world.is_stock_core_decl(callee);
            if is_lean_tail && !self.defined_fns.contains(callee) {
                self.extern_fn_decls.insert((callee.clone(), arity));
            }
            self.private_ccc_wrappers
                .insert((callee.clone(), arity, is_lean_tail));
            private_ccc_sym(callee)
        }
    }

    fn intern_static_pap(&mut self, callee: &ExeName, arity: usize) -> usize {
        let key = (callee.clone(), arity);
        if let Some(&id) = self.static_pap_map.get(&key) {
            return id;
        }
        let csym = self.resolve_closure_sym(callee, arity);
        let id = self.static_paps.len();
        self.static_paps.push((callee.clone(), arity, csym));
        self.static_pap_map.insert(key, id);
        id
    }
}

pub(crate) struct ExeFun<'a, 'b> {
    m: &'a mut ModuleEmitter<'b>,
    me_name: &'a ExeName,
    callees: &'a [ExeName],
    code: &'a Code,
    nparams: usize,
    ret_ty: Ty,
    out: String,
    tmp: u32,
    label: u32,
    buf: usize,
    wide_tail: bool,
}

impl ExeFun<'_, '_> {
    pub(crate) fn t(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }
    pub(crate) fn l(&mut self) -> String {
        self.label += 1;
        format!("l{}", self.label)
    }
    pub(crate) fn line(&mut self, s: &str) {
        self.out.push_str("  ");
        self.out.push_str(s);
        self.out.push('\n');
    }
    pub(crate) fn begin(&mut self, label: &str) {
        let _ = writeln!(self.out, "{label}:");
    }
    pub(crate) fn cur(&mut self) -> String {
        let l = self.l();
        self.line(&format!("br label %{l}"));
        self.begin(&l);
        l
    }
    pub(crate) fn declare_c(&mut self, sym: &str, decl: &str) {
        self.m.declare_c(sym, decl);
    }
    pub(crate) fn static_str_ptr(&mut self, s: &str) -> String {
        let id = self.m.intern_str(s);
        let r = self.t();
        self.line(&format!("{r} = ptrtoint ptr @str.{id} to i64"));
        r
    }
    fn rd(&mut self, x: u32) -> String {
        let t = self.t();
        self.line(&format!("{t} = load i64, ptr %v{x}"));
        t
    }
    fn arg(&mut self, a: &Arg) -> String {
        match a {
            Arg::Var(x) => self.rd(*x),
            Arg::Erased => "1".to_owned(),
        }
    }
    pub(crate) fn is_scalar(&mut self, o: &str) -> String {
        let b = self.t();
        self.line(&format!("{b} = and i64 {o}, 1"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {b}, 0"));
        c
    }
    /// Record for LLVM that `o` is a heap object pointer (`(o & 1) == 0`), emitted only right
    /// before an unconditional dereference of `o` as an aligned `lean_object*` (matching clang's
    /// aligned-pointer propagation on `lean_ctor_get` / `lean_is_exclusive`).
    pub(crate) fn assume_heap(&mut self, o: &str) {
        let b = self.t();
        self.line(&format!("{b} = and i64 {o}, 1"));
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {b}, 0"));
        self.line(&format!("call void @llvm.assume(i1 {c})"));
    }
    pub(crate) fn bx(&mut self, n: &str) -> String {
        let s = self.t();
        self.line(&format!("{s} = shl i64 {n}, 1"));
        let r = self.t();
        self.line(&format!("{r} = or i64 {s}, 1"));
        r
    }
    pub(crate) fn unbx(&mut self, o: &str) -> String {
        let r = self.t();
        self.line(&format!("{r} = lshr i64 {o}, 1"));
        r
    }
    pub(crate) fn at(&mut self, o: &str, off: u64) -> String {
        let p = self.t();
        self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
        if off == 0 {
            p
        } else {
            let q = self.t();
            self.line(&format!("{q} = getelementptr i8, ptr {p}, i64 {off}"));
            q
        }
    }
    pub(crate) fn load(&mut self, ty: &str, o: &str, off: u64) -> String {
        let p = self.at(o, off);
        let v = self.t();
        self.line(&format!("{v} = load {ty}, ptr {p}"));
        if ty == "i64" {
            v
        } else {
            let z = self.t();
            self.line(&format!("{z} = zext {ty} {v} to i64"));
            z
        }
    }
    pub(crate) fn store(&mut self, ty: &str, o: &str, off: u64, v: &str) {
        let p = self.at(o, off);
        let val = if ty == "i64" {
            v.to_owned()
        } else {
            let t = self.t();
            self.line(&format!("{t} = trunc i64 {v} to {ty}"));
            t
        };
        self.line(&format!("store {ty} {val}, ptr {p}"));
    }
    pub(crate) fn phi(&mut self, a: (&str, &str), b: (&str, &str)) -> String {
        let r = self.t();
        self.line(&format!(
            "{r} = phi i64 [ {}, %{} ], [ {}, %{} ]",
            a.0, a.1, b.0, b.1
        ));
        r
    }
    pub(crate) fn inc_n(&mut self, o: &str, n: u32) {
        if n == 0 {
            return;
        }
        if n <= LEAN_RC_INC_MAX {
            self.line(&format!("call void @lean_inc(i64 {o}, i32 {n})"));
        } else {
            let s = self.is_scalar(o);
            let (do_inc, done) = (self.l(), self.l());
            self.line(&format!("br i1 {s}, label %{done}, label %{do_inc}"));
            self.begin(&do_inc);
            let p = self.t();
            self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
            self.line(&format!("call void @lean_inc_ref_huge_n(ptr {p}, i64 {n})"));
            self.line(&format!("br label %{done}"));
            self.begin(&done);
        }
    }
    pub(crate) fn inc_ref_n(&mut self, o: &str, n: u32) {
        if n == 0 {
            return;
        }
        if n <= LEAN_RC_INC_MAX {
            self.line(&format!("call void @lean_inc_ref(i64 {o}, i32 {n})"));
        } else {
            let p = self.t();
            self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
            self.line(&format!("call void @lean_inc_ref_huge_n(ptr {p}, i64 {n})"));
        }
    }
    pub(crate) fn dec_obj(&mut self, o: &str) {
        self.line(&format!("call void @lean_dec(i64 {o})"));
    }
    pub(crate) fn dec_ref(&mut self, o: &str) {
        self.line(&format!("call void @lean_dec_ref(i64 {o})"));
    }
    fn fill_buf(&mut self, vs: &[String]) {
        if vs.len() > self.buf {
            self.buf = vs.len();
        }
        for (i, v) in vs.iter().enumerate() {
            let p = self.t();
            self.line(&format!("{p} = getelementptr i64, ptr %buf, i64 {i}"));
            self.line(&format!("store i64 {v}, ptr {p}"));
        }
    }

    /// Stock `lean_alloc_ctor_memory` (`lean.h:527-572`): uses `lean_alloc_small_object_core`
    /// (with heartbeat accounting) up to 1024 B, or `lean_inc_heartbeat` + `mi_malloc` + OOM panic
    /// above 1024 B, writes the ST header (`m_rc = 1, m_cs_sz = sz, m_other = objs, m_tag = tag`),
    /// and zeroes the rounded scalar/padding tail.
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalars: u32) -> String {
        let raw_sz = 8u64 + 8 * (objs as u64) + (scalars as u64);
        let sz = (raw_sz + 7) & !7;
        debug_assert!(sz <= u16::MAX as u64);
        let p = self.t();
        if sz <= 1024 {
            self.line(&format!(
                "{p} = call noalias ptr @lean_alloc_small_object_core(i32 {sz})"
            ));
        } else {
            self.line("call void @lean_inc_heartbeat()");
            self.line(&format!("{p} = call noalias ptr @mi_malloc(i64 {sz})"));
            let is_null = self.t();
            self.line(&format!("{is_null} = icmp eq ptr {p}, null"));
            let (oom, ok) = (self.l(), self.l());
            self.line(&format!("br i1 {is_null}, label %{oom}, label %{ok}, !prof !0"));
            self.begin(&oom);
            self.line("call void @lean_internal_panic_out_of_memory()");
            self.line("unreachable");
            self.begin(&ok);
        }
        self.line(&format!("store i32 1, ptr {p}, align 4"));
        let upper = (sz as u32) | ((objs & 0xff) << 16) | ((tag & 0xff) << 24);
        let p4 = self.t();
        self.line(&format!("{p4} = getelementptr inbounds i8, ptr {p}, i64 4"));
        self.line(&format!("store i32 {upper}, ptr {p4}, align 4"));
        let tail_words = (sz - 8 - 8 * (objs as u64)) / 8;
        let base_off = 8 + 8 * (objs as u64);
        if tail_words <= 4 {
            for w in 0..tail_words {
                let tp = self.t();
                let off = base_off + 8 * w;
                self.line(&format!("{tp} = getelementptr i8, ptr {p}, i64 {off}"));
                self.line(&format!("store i64 0, ptr {tp}, align 8"));
            }
        } else {
            let tp = self.t();
            self.line(&format!("{tp} = getelementptr i8, ptr {p}, i64 {base_off}"));
            self.line(&format!(
                "call void @llvm.memset.p0.i64(ptr align 8 {tp}, i8 0, i64 {}, i1 false)",
                tail_words * 8
            ));
        }
        let r = self.t();
        self.line(&format!("{r} = ptrtoint ptr {p} to i64"));
        r
    }

    fn ctor_fields(&mut self, r: &str, ys: &[Arg]) {
        for (i, a) in ys.iter().enumerate() {
            let v = self.arg(a);
            self.store("i64", r, layout::ctor_word(i as u64), &v);
        }
    }

    fn widen_from_c_abi(&mut self, raw: &str, ty: &Ty) -> String {
        let ct = c_abi_ty(ty);
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => {
                let z = self.t();
                self.line(&format!("{z} = zext {ct} {raw} to i64"));
                z
            }
            Ty::Float => {
                let b = self.t();
                self.line(&format!("{b} = bitcast double {raw} to i64"));
                b
            }
            Ty::Float32 => {
                let b = self.t();
                self.line(&format!("{b} = bitcast float {raw} to i32"));
                let z = self.t();
                self.line(&format!("{z} = zext i32 {b} to i64"));
                z
            }
            _ => raw.to_owned(),
        }
    }

    fn narrow_for_c_abi(&mut self, v: &str, ty: &Ty) -> String {
        let ct = c_abi_ty(ty);
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => {
                let t = self.t();
                self.line(&format!("{t} = trunc i64 {v} to {ct}"));
                t
            }
            Ty::Float => {
                let t = self.t();
                self.line(&format!("{t} = bitcast i64 {v} to double"));
                t
            }
            Ty::Float32 => {
                let t32 = self.t();
                self.line(&format!("{t32} = trunc i64 {v} to i32"));
                let tf = self.t();
                self.line(&format!("{tf} = bitcast i32 {t32} to float"));
                tf
            }
            _ => v.to_owned(),
        }
    }

    fn call_c_extern(&mut self, callee: &ExeName, sig: &CExternSig, vs: &[String], tail: bool) -> String {
        match &sig.kind {
            ExternEntryKind::Standard(c_sym) => {
                // Match `EmitC.lean:644`: standard C externs drop BOTH `Void` and `Erased` params.
                let mut filtered_vs = Vec::with_capacity(vs.len());
                let mut filtered_tys = Vec::with_capacity(vs.len());
                for (v, &ty) in vs.iter().zip(&sig.params) {
                    if matches!(ty, Ty::Void | Ty::Erased) {
                        continue;
                    }
                    filtered_vs.push(v.clone());
                    filtered_tys.push(ty);
                }

                // 1. Lower `static inline` `lean.h` functions directly in LLVM IR.
                if let Some(res) = emit_lean_h_inline(self, c_sym, &filtered_vs, sig.ret) {
                    return res;
                }

                // 2. Fast LLVM intrinsics for libm `fabs`/`sqrt`.
                if c_sym == "fabs" && filtered_vs.len() == 1 {
                    let d = self.narrow_for_c_abi(&filtered_vs[0], &Ty::Float);
                    let r = self.t();
                    self.line(&format!("{r} = call double @llvm.fabs.f64(double {d})"));
                    return self.widen_from_c_abi(&r, &Ty::Float);
                }
                if c_sym == "sqrt" && filtered_vs.len() == 1 {
                    let d = self.narrow_for_c_abi(&filtered_vs[0], &Ty::Float);
                    let r = self.t();
                    self.line(&format!("{r} = call double @llvm.sqrt.f64(double {d})"));
                    return self.widen_from_c_abi(&r, &Ty::Float);
                }

                // 3. Direct C-ABI call to exported symbol in `libleanrt.a`, `libleancpp.a`,
                //    `libInit.a`/`libLean.a`, `libm`, or user C objects.
                let mut c_args = Vec::with_capacity(filtered_vs.len());
                let mut param_tys = Vec::with_capacity(filtered_vs.len());
                for (v, ty) in filtered_vs.iter().zip(&filtered_tys) {
                    let pty = c_abi_param_ty(ty);
                    param_tys.push(pty);
                    let cv = self.narrow_for_c_abi(v, ty);
                    c_args.push(format!("{pty} {cv}"));
                }
                let ret_decl = c_abi_ret_ty(&sig.ret);
                let decl = format!("declare {ret_decl} @{c_sym}({}) nounwind", param_tys.join(", "));
                self.m.declare_c(c_sym, &decl);
                let raw = self.t();
                self.line(&format!(
                    "{raw} = call {ret_decl} @{c_sym}({})",
                    c_args.join(", ")
                ));
                self.widen_from_c_abi(&raw, &sig.ret)
            }
            ExternEntryKind::Inline(pat) => self.eval_inline_extern(callee, pat, sig, vs),
            ExternEntryKind::Opaque => self.call_lean_fn(callee, vs, tail),
            ExternEntryKind::Adhoc => {
                panic!("failed to emit extern application: {callee}")
            }
        }
    }

    /// Lower common `@[extern c inline "..."]` patterns (`#k`, integer literals, simple binary ops).
    fn eval_inline_extern(&mut self, callee: &ExeName, pat: &str, sig: &CExternSig, vs: &[String]) -> String {
        let trimmed = pat.trim();
        let arg_of = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if let Some(rest) = t.strip_prefix('#')
                && let Ok(idx) = rest.parse::<usize>()
                && idx >= 1
                && idx <= vs.len()
            {
                return Some(vs[idx - 1].clone());
            }
            if let Ok(n) = t.parse::<i64>() {
                return Some(n.to_string());
            }
            None
        };
        if let Some(v) = arg_of(trimmed) {
            return v;
        }
        for (op_str, ll_op) in [
            (" + ", "add"),
            (" - ", "sub"),
            (" * ", "mul"),
            (" & ", "and"),
            (" | ", "or"),
            (" ^ ", "xor"),
        ] {
            if let Some((lhs, rhs)) = trimmed.split_once(op_str)
                && let (Some(a), Some(b)) = (arg_of(lhs), arg_of(rhs))
            {
                let r = self.t();
                self.line(&format!("{r} = {ll_op} i64 {a}, {b}"));
                let mask = match sig.ret {
                    Ty::U8 => Some(0xFFu64),
                    Ty::U16 => Some(0xFFFFu64),
                    Ty::U32 => Some(0xFFFF_FFFFu64),
                    _ => None,
                };
                if let Some(m) = mask {
                    let mv = self.t();
                    self.line(&format!("{mv} = and i64 {r}, {m}"));
                    return mv;
                }
                return r;
            }
        }
        panic!("lean-native exe: unsupported @[extern inline] pattern on `{callee}`: {pat:?}")
    }

    /// Call a Lean-defined function: uses stock C ABI (`ccc` + `zeroext`) when `callee` lives in
    /// stock's prebuilt core archives, and fast internal `@t_*` otherwise.
    fn call_lean_fn(&mut self, name: &ExeName, vs: &[String], tail: bool) -> String {
        if self.m.world.is_stock_core_decl(name) {
            return self.call_stock_core_fn(name, vs);
        }
        self.call_tail_fn(name, vs, tail)
    }

    /// Call a function defined in stock's prebuilt `libInit.a`/`libStd.a`/`libLean.a`/`libLake.a`
    /// using stock `EmitC.lean:942-964`'s exact C ABI (dropping `Ty::Void`, `zeroext` on `i8`/`i16`,
    /// `ptr %buf` for `> 16` boxed functions).
    fn call_stock_core_fn(&mut self, name: &ExeName, vs: &[String]) -> String {
        let c_sym = self.m.world.c_name(name);
        let (ptys, ret) = self
            .m
            .world
            .decl_sig(name)
            .unwrap_or_else(|| (vec![Ty::Object; vs.len()], Ty::Object));
        let non_void: Vec<(String, Ty)> = vs
            .iter()
            .zip(ptys.iter())
            .filter(|(_, ty)| !matches!(ty, Ty::Void))
            .map(|(v, &ty)| (v.clone(), ty))
            .collect();
        let ret_decl = c_abi_ret_ty(&ret);
        let boxed_wide = non_void.len() > 16 && name.is_boxed();
        if boxed_wide {
            let words: Vec<String> = non_void.iter().map(|(v, _)| v.clone()).collect();
            self.fill_buf(&words);
            let decl = format!("declare {ret_decl} @{c_sym}(ptr) nounwind");
            self.m.declare_c(&c_sym, &decl);
            let raw = self.t();
            self.line(&format!("{raw} = call {ret_decl} @{c_sym}(ptr %buf)"));
            self.widen_from_c_abi(&raw, &ret)
        } else {
            let mut c_args = Vec::with_capacity(non_void.len());
            let mut param_tys = Vec::with_capacity(non_void.len());
            for (v, ty) in &non_void {
                let pty = c_abi_param_ty(ty);
                param_tys.push(pty);
                let cv = self.narrow_for_c_abi(v, ty);
                c_args.push(format!("{pty} {cv}"));
            }
            let decl = format!("declare {ret_decl} @{c_sym}({}) nounwind", param_tys.join(", "));
            self.m.declare_c(&c_sym, &decl);
            let raw = self.t();
            self.line(&format!(
                "{raw} = call {ret_decl} @{c_sym}({})",
                c_args.join(", ")
            ));
            self.widen_from_c_abi(&raw, &ret)
        }
    }

    fn call_tail_fn(&mut self, name: &ExeName, vs: &[String], tail: bool) -> String {
        let sym = fn_sym(name);
        if !self.m.defined_fns.contains(name) {
            self.m.extern_fn_decls.insert((name.clone(), vs.len()));
        }
        let mut args: Vec<String> = vs.iter().map(|v| format!("i64 {v}")).collect();
        if exe_tail_padded(args.len()) {
            args.push("i64 0".into());
        }
        let callee_cc = exe_fn_cc(vs.len());
        let caller_cc = exe_fn_cc(self.nparams);
        let ret = self.m.fn_ret_ty(name);
        let rty = exe_fn_ret_ty(vs.len(), &ret);
        let raw = self.t();
        if !tail && exe_tail_shimmed(args.len()) {
            self.m.shims.insert(args.len());
            self.line(&format!(
                "{raw} = call i64 @leap.exe.tshim.{}(ptr {sym}, {})",
                args.len(),
                args.join(", ")
            ));
            return raw;
        }
        self.wide_tail |= exe_tail_shimmed(args.len());
        let kw = if tail && callee_cc == caller_cc { "tail " } else { "" };
        self.line(&format!(
            "{raw} = {kw}call {callee_cc}{rty} {sym}({})",
            args.join(", ")
        ));
        if rty == "i64" {
            raw
        } else {
            self.widen_from_c_abi(&raw, &ret)
        }
    }

    fn eval_expr(&mut self, e: &Expr, ty: &Ty, tail: bool) -> String {
        match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    (((info.cidx as u64) << 1) | 1).to_string()
                } else {
                    let r = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                    self.ctor_fields(&r, &ys[..info.size as usize]);
                    r
                }
            }
            Expr::Reset(n, y) => {
                // Match `EmitC.lean:591-600`: `Reset` is always emitted on a heap object.
                let o = self.rd(*y);
                self.assume_heap(&o);
                let p = self.t();
                self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
                let rc = self.t();
                self.line(&format!("{rc} = load i32, ptr {p}, align 4"));
                let c = self.t();
                self.line(&format!("{c} = icmp eq i32 {rc}, 1"));
                let (excl, shared, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{excl}, label %{shared}"));
                self.begin(&excl);
                for i in 0..*n {
                    let f = self.load("i64", &o, layout::ctor_word(i as u64));
                    self.dec_obj(&f);
                }
                let excl_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&shared);
                self.dec_ref(&o);
                let shared_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&o, &excl_end), ("1", &shared_end))
            }
            Expr::Reuse(y, info, upd, ys) => {
                let o = self.rd(*y);
                let s = self.is_scalar(&o);
                let (fresh, keep, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{fresh}, label %{keep}"));
                self.begin(&fresh);
                let n = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                let fresh_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&keep);
                if *upd {
                    self.store("i8", &o, layout::TAG, &info.cidx.to_string());
                }
                let keep_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let r = self.phi((&n, &fresh_end), (&o, &keep_end));
                self.ctor_fields(&r, &ys[..info.size as usize]);
                r
            }
            Expr::Proj(i, y) | Expr::UProj(i, y) => {
                let o = self.rd(*y);
                self.assume_heap(&o);
                self.load("i64", &o, layout::ctor_word(*i as u64))
            }
            Expr::SProj(n, off, y) => {
                let o = self.rd(*y);
                self.assume_heap(&o);
                self.load(scalar_ll_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64))
            }
            Expr::Fap(k, ys) => {
                let callee = self.callees[*k as usize].clone();
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                if let Some(sig) = self.m.world.c_extern(&callee) {
                    return self.call_c_extern(&callee, &sig, &vs, tail);
                }
                if vs.is_empty() {
                    // Static `.rodata` simple ground declaration (`SimpleGroundExpr.lean` / `EmitC.lean:309`).
                    if let Some(gsym) = self.m.static_ground.get(&callee).cloned() {
                        let r = self.t();
                        self.line(&format!("{r} = ptrtoint ptr {gsym} to i64"));
                        return r;
                    }
                    // Local closed term: lazy thread-safe `lean_*_once` fast/cold path (`EmitC.lean:633`).
                    if let Some(&cty) = self.m.local_closed_terms.get(&callee) {
                        let mang = callee.mangle("");
                        let (cold_fn, ct, ret_decl) = once_cold_fn(&cty);
                        let st = self.t();
                        self.line(&format!(
                            "{st} = load atomic i32, ptr @closed.{mang}.once acquire, align 4"
                        ));
                        let ok = self.t();
                        self.line(&format!("{ok} = icmp eq i32 {st}, 1"));
                        let (fast, slow, done) = (self.l(), self.l(), self.l());
                        self.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
                        self.begin(&fast);
                        let vf = self.t();
                        self.line(&format!("{vf} = load {ct}, ptr @closed.{mang}.val"));
                        let wf = self.widen_from_c_abi(&vf, &cty);
                        let fast_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&slow);
                        let vs_val = self.t();
                        self.line(&format!(
                            "{vs_val} = call {ret_decl} {cold_fn}(ptr @closed.{mang}.val, ptr @closed.{mang}.once, ptr @closed.{mang}.init)"
                        ));
                        let ws = self.widen_from_c_abi(&vs_val, &cty);
                        let slow_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&done);
                        return self.phi((&wf, &fast_end), (&ws, &slow_end));
                    }
                    let gty = self
                        .m
                        .defined_globals
                        .get(&callee)
                        .copied()
                        .or_else(|| self.m.world.nullary_ty(&callee))
                        .unwrap_or(Ty::Object);
                    let ct = c_abi_ty(&gty);
                    let g = public_c_sym(self.m.world, &callee);
                    if !self.m.defined_globals.contains_key(&callee) {
                        self.m.extern_global_decls.insert((g.clone(), ct));
                    }
                    let raw = self.t();
                    self.line(&format!("{raw} = load {ct}, ptr {g}"));
                    return self.widen_from_c_abi(&raw, &gty);
                }
                self.call_lean_fn(&callee, &vs, tail)
            }
            Expr::Pap(k, ys) => {
                let callee = self.callees[*k as usize].clone();
                let arity = self.m.world.arity(&callee).unwrap_or_else(|| {
                    panic!("lean-native exe: missing arity for Pap callee '{callee}'")
                });
                if ys.is_empty() {
                    let id = self.m.intern_static_pap(&callee, arity);
                    let r = self.t();
                    self.line(&format!("{r} = ptrtoint ptr @pap.{id} to i64"));
                    return r;
                }
                let csym = self.m.resolve_closure_sym(&callee, arity);
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                // Stock `lean_alloc_closure` (`lean.h:985-994`): `lean_alloc_object(24 + 8 * fixed)`.
                let fixed = vs.len();
                let total_bytes = layout::CLOSURE_ARGS + 8 * (fixed as u64);
                let obj = self.t();
                self.line(&format!("{obj} = call i64 @lean_alloc_object(i64 {total_bytes})"));
                self.store("i32", &obj, 0, "1");
                self.store("i8", &obj, layout::OTHER, "0");
                self.store("i8", &obj, layout::TAG, "245");
                let fun_p = self.at(&obj, layout::CLOSURE_FUN);
                self.line(&format!("store ptr {csym}, ptr {fun_p}"));
                self.store("i16", &obj, layout::CLOSURE_ARITY, &arity.to_string());
                self.store("i16", &obj, layout::CLOSURE_FIXED, &fixed.to_string());
                for (i, v) in vs.iter().enumerate() {
                    self.store("i64", &obj, layout::CLOSURE_ARGS + 8 * (i as u64), v);
                }
                obj
            }
            Expr::Ap(x, ys) => {
                let f = self.rd(*x);
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                if vs.is_empty() {
                    return f;
                }
                if vs.len() <= 16 {
                    let mut args = Vec::with_capacity(1 + vs.len());
                    args.push(format!("i64 {f}"));
                    for v in &vs {
                        args.push(format!("i64 {v}"));
                    }
                    let r = self.t();
                    let kw = if tail && exe_fn_cc(self.nparams).is_empty() && vs.len() <= 5 {
                        "tail call"
                    } else {
                        "call"
                    };
                    self.line(&format!("{r} = {kw} i64 @lean_apply_{}({})", vs.len(), args.join(", ")));
                    r
                } else {
                    self.fill_buf(&vs);
                    let r = self.t();
                    self.line(&format!(
                        "{r} = call i64 @lean_apply_n(i64 {f}, i32 {}, ptr %buf)",
                        vs.len()
                    ));
                    r
                }
            }
            Expr::Box(bty, x) => {
                let v = self.rd(*x);
                match bty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.bx(&v),
                    Ty::U64 | Ty::USize | Ty::Float => {
                        let o = self.alloc_ctor(0, 0, 8);
                        self.store("i64", &o, layout::HEADER, &v);
                        o
                    }
                    Ty::Float32 => {
                        let o = self.alloc_ctor(0, 0, 4);
                        self.store("i32", &o, layout::HEADER, &v);
                        o
                    }
                    _ => v,
                }
            }
            Expr::Unbox(x) => {
                let o = self.rd(*x);
                match ty {
                    Ty::U8 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 255"));
                        m
                    }
                    Ty::U16 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 65535"));
                        m
                    }
                    Ty::U32 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 4294967295"));
                        m
                    }
                    Ty::U64 | Ty::USize | Ty::Float => self.load("i64", &o, layout::HEADER),
                    Ty::Float32 => self.load("i32", &o, layout::HEADER),
                    _ => o,
                }
            }
            Expr::Lit(Lit::Num(n)) => {
                if ty.is_obj() {
                    if n.is_scalar() {
                        (((n.to_u64_wrapping()) << 1) | 1).to_string()
                    } else {
                        let dec = n.big().to_string();
                        let id = self.m.intern_nat(&dec);
                        let st = self.t();
                        self.line(&format!(
                            "{st} = load atomic i32, ptr @nat.once.{id} acquire, align 4"
                        ));
                        let ok = self.t();
                        self.line(&format!("{ok} = icmp eq i32 {st}, 1"));
                        let (fast, slow, done) = (self.l(), self.l(), self.l());
                        self.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
                        self.begin(&fast);
                        let vf = self.t();
                        self.line(&format!("{vf} = load i64, ptr @nat.val.{id}"));
                        self.line(&format!("br label %{done}"));
                        self.begin(&slow);
                        let vs_val = self.t();
                        self.line(&format!(
                            "{vs_val} = call i64 @lean_obj_once_cold(ptr @nat.val.{id}, ptr @nat.once.{id}, ptr @nat.init.{id})"
                        ));
                        let slow_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&done);
                        self.phi((&vf, &fast), (&vs_val, &slow_end))
                    }
                } else {
                    n.to_u64_wrapping().to_string()
                }
            }
            Expr::Lit(Lit::Str(s)) => self.static_str_ptr(s.as_str()),
            Expr::IsShared(x) => {
                // Match `EmitC.lean:693`: `!lean_is_exclusive(x)` (always a heap object).
                let o = self.rd(*x);
                self.assume_heap(&o);
                let p = self.t();
                self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
                let rc = self.t();
                self.line(&format!("{rc} = load i32, ptr {p}, align 4"));
                let ne1 = self.t();
                self.line(&format!("{ne1} = icmp ne i32 {rc}, 1"));
                let v = self.t();
                self.line(&format!("{v} = zext i1 {ne1} to i64"));
                v
            }
        }
    }

    fn emit_block(&mut self, b: &Block) {
        let tail_var = match &*b.term {
            Term::Ret(Arg::Var(x)) => Some(*x),
            _ => None,
        };
        let n = b.instrs.len();
        for (idx, ins) in b.instrs.iter().enumerate() {
            let is_tail_vdecl =
                idx + 1 == n && matches!(ins, Instr::VDecl(x, _, _) if tail_var == Some(*x));
            match ins {
                Instr::VDecl(x, ty, e) => {
                    // Self-tail-call loop lowering.
                    if is_tail_vdecl
                        && let Expr::Fap(k, ys) = e
                        && &self.callees[*k as usize] == self.me_name
                        && ys.len() == self.nparams
                        && self.nparams > 0
                    {
                        let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                        for (&p, v) in self.code.params.iter().zip(&vs) {
                            self.line(&format!("store i64 {v}, ptr %v{p}"));
                        }
                        self.line("br label %start");
                        return;
                    }
                    let v = self.eval_expr(e, ty, is_tail_vdecl);
                    self.line(&format!("store i64 {v}, ptr %v{x}"));
                }
                Instr::Set(x, i, a) => {
                    let o = self.rd(*x);
                    self.assume_heap(&o);
                    let v = self.arg(a);
                    self.store("i64", &o, layout::ctor_word(*i as u64), &v);
                }
                Instr::SetTag(x, c) => {
                    let o = self.rd(*x);
                    self.assume_heap(&o);
                    self.store("i8", &o, layout::TAG, &c.to_string());
                }
                Instr::USet(x, i, y) => {
                    let o = self.rd(*x);
                    self.assume_heap(&o);
                    let v = self.rd(*y);
                    self.store("i64", &o, layout::ctor_word(*i as u64), &v);
                }
                Instr::SSet(x, n_objs, off, y, ty) => {
                    let o = self.rd(*x);
                    self.assume_heap(&o);
                    let v = self.rd(*y);
                    self.store(
                        scalar_ll_ty(ty),
                        &o,
                        layout::ctor_scalar(*n_objs as u64, *off as u64),
                        &v,
                    );
                }
                Instr::Inc(x, cnt, check) => {
                    let o = self.rd(*x);
                    if *check {
                        self.inc_n(&o, *cnt);
                    } else {
                        self.inc_ref_n(&o, *cnt);
                    }
                }
                Instr::Dec(x, cnt, check) => {
                    let o = self.rd(*x);
                    for _ in 0..*cnt {
                        if *check {
                            self.dec_obj(&o);
                        } else {
                            self.dec_ref(&o);
                        }
                    }
                }
                Instr::Del(x) => {
                    // Match `lean.h:611-615` (`lean_del_object`): `x` comes from `Reset`, which
                    // yields `lean_box(0)` (scalar) when the source object was shared.
                    let o = self.rd(*x);
                    let s = self.is_scalar(&o);
                    let (del, done) = (self.l(), self.l());
                    self.line(&format!("br i1 {s}, label %{done}, label %{del}, !prof !0"));
                    self.begin(&del);
                    let p = self.t();
                    self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
                    self.line(&format!("call void @lean_free_object(ptr {p})"));
                    self.line(&format!("br label %{done}"));
                    self.begin(&done);
                }
            }
        }
        match &*b.term {
            Term::Ret(a) => {
                let v = self.arg(a);
                let ret_ty = self.ret_ty;
                let rty = exe_fn_ret_ty(self.nparams, &ret_ty);
                if rty == "i64" {
                    self.line(&format!("ret i64 {v}"));
                } else {
                    let rv = self.narrow_for_c_abi(&v, &ret_ty);
                    self.line(&format!("ret {rty} {rv}"));
                }
            }
            Term::Jmp(j, ys) => {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let params: Vec<u32> = self.code.jps[*j as usize].params.iter().map(|p| p.x).collect();
                for (p, v) in params.into_iter().zip(&vs) {
                    self.line(&format!("store i64 {v}, ptr %v{p}"));
                }
                self.line(&format!("br label %jp{j}"));
            }
            Term::Unreachable => {
                self.line("call void @lean_internal_panic_unreachable()");
                self.line("unreachable");
            }
            Term::Case(_, x, ty, alts) => {
                let v = self.rd(*x);
                let tag = if ty.is_obj() {
                    let sc = self.is_scalar(&v);
                    let (l_sc, l_ob, l_end) = (self.l(), self.l(), self.l());
                    self.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_ob}"));
                    self.begin(&l_sc);
                    let ts = self.unbx(&v);
                    self.line(&format!("br label %{l_end}"));
                    self.begin(&l_ob);
                    let to = self.load("i8", &v, layout::TAG);
                    self.line(&format!("br label %{l_end}"));
                    self.begin(&l_end);
                    self.phi((&ts, &l_sc), (&to, &l_ob))
                } else {
                    v
                };
                // Match `EmitC.lean:874-891`: an exhaustive `Case` (no explicit default arm) uses
                // its last arm as the `switch` default so 2-arm cases lower to a single compare
                // without an unreachable panic block.
                let mut default_lbl = None;
                let mut cases = Vec::new();
                let mut alt_blocks = Vec::new();
                for (cidx, _, blk) in alts {
                    let lbl = self.l();
                    if let Some(c) = cidx {
                        cases.push((*c, lbl.clone()));
                    } else {
                        default_lbl = Some(lbl.clone());
                    }
                    alt_blocks.push((lbl, blk));
                }
                let mut emit_unreachable_def = false;
                let def = if let Some(d) = default_lbl {
                    d
                } else if let Some((_, last_lbl)) = cases.pop() {
                    last_lbl
                } else {
                    emit_unreachable_def = true;
                    self.l()
                };
                let mut sw = format!("switch i64 {tag}, label %{def} [");
                for (c, lbl) in &cases {
                    let _ = write!(sw, " i64 {c}, label %{lbl}");
                }
                sw.push_str(" ]");
                self.line(&sw);
                for (lbl, blk) in alt_blocks {
                    self.begin(&lbl);
                    self.emit_block(blk);
                }
                if emit_unreachable_def {
                    self.begin(&def);
                    self.line("call void @lean_internal_panic_unreachable()");
                    self.line("unreachable");
                }
            }
        }
    }
}

/// Emit a public C-ABI entry `@<c_sym_name>` forwarding to internal `@t_<mangled>`,
/// following `EmitC.lean:942-964`:
/// - Drops `Ty::Void` parameters (`paramsWithoutVoid`), so zero-arg IO actions take `()` in C.
/// - Uses `ptr %_args` (`lean_object**`) strictly when `c_ps.len() > 16 && is_boxed_name(decl_name)`;
///   unboxed 17+ arg `@[export]`s receive all parameters directly via C ABI.
/// - Applies `zeroext` to `i8`/`i16` parameters and return values (required by clang callees and
///   Apple AArch64 ABI) and emits `dso_local` + `nounwind uwtable` matching stock `leanc` C mode.
fn emit_public_c_wrapper(
    body_out: &mut String,
    shims: &mut BTreeSet<usize>,
    decl_name: &ExeName,
    c_sym_name: &str,
    head: &DeclHead,
) {
    let n = head.params.len();
    let c_ps: Vec<(usize, &Ty)> = head
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| !matches!(p.ty, Ty::Void))
        .map(|(i, p)| (i, &p.ty))
        .collect();
    let ret_decl = c_abi_ret_ty(&head.ret);
    let ret_ct = c_abi_ty(&head.ret);
    let sym = fn_sym(decl_name);
    let boxed_wide = c_ps.len() > 16 && decl_name.is_boxed();

    let mut call_args: Vec<String> = vec!["i64 1".to_owned(); n];
    if boxed_wide {
        let _ = writeln!(body_out, "define dso_local {ret_decl} @{c_sym_name}(ptr %_args) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        for (ci, (pi, _)) in c_ps.iter().enumerate() {
            let _ = writeln!(body_out, "  %ap{ci} = getelementptr i64, ptr %_args, i64 {ci}");
            let _ = writeln!(body_out, "  %a{ci} = load i64, ptr %ap{ci}");
            call_args[*pi] = format!("i64 %a{ci}");
        }
    } else {
        let cparams: String = c_ps
            .iter()
            .enumerate()
            .map(|(ci, (_, ty))| format!("{} %ca{ci}", c_abi_param_ty(ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(body_out, "define dso_local {ret_decl} @{c_sym_name}({cparams}) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        for (ci, (pi, ty)) in c_ps.iter().enumerate() {
            let w = match ty {
                Ty::U8 | Ty::U16 | Ty::U32 => {
                    let _ = writeln!(body_out, "  %w{ci} = zext {} %ca{ci} to i64", c_abi_ty(ty));
                    format!("i64 %w{ci}")
                }
                Ty::Float => {
                    let _ = writeln!(body_out, "  %w{ci} = bitcast double %ca{ci} to i64");
                    format!("i64 %w{ci}")
                }
                Ty::Float32 => {
                    let _ = writeln!(body_out, "  %wb{ci} = bitcast float %ca{ci} to i32");
                    let _ = writeln!(body_out, "  %w{ci} = zext i32 %wb{ci} to i64");
                    format!("i64 %w{ci}")
                }
                _ => format!("i64 %ca{ci}"),
            };
            call_args[*pi] = w;
        }
    }
    if exe_tail_padded(n) {
        call_args.push("i64 0".into());
    }
    let cc = exe_fn_cc(n);
    let inner_rty = exe_fn_ret_ty(n, &head.ret);
    if exe_tail_shimmed(call_args.len()) {
        shims.insert(call_args.len());
        let _ = writeln!(
            body_out,
            "  %r = call i64 @leap.exe.tshim.{}(ptr {sym}, {})",
            call_args.len(),
            call_args.join(", ")
        );
    } else {
        let direct_ret = inner_rty == ret_ct;
        let tail_kw = if cc.is_empty() && direct_ret { "tail " } else { "" };
        let _ = writeln!(
            body_out,
            "  %r = {tail_kw}call {cc}{inner_rty} {sym}({})",
            call_args.join(", ")
        );
        if direct_ret {
            let _ = writeln!(body_out, "  ret {ret_ct} %r\n}}");
            return;
        }
    }
    match head.ret {
        Ty::U8 | Ty::U16 | Ty::U32 => {
            let _ = writeln!(body_out, "  %rc = trunc i64 %r to {ret_ct}\n  ret {ret_ct} %rc");
        }
        Ty::Float => body_out.push_str("  %rc = bitcast i64 %r to double\n  ret double %rc\n"),
        Ty::Float32 => body_out.push_str(
            "  %r32 = trunc i64 %r to i32\n  %rc = bitcast i32 %r32 to float\n  ret float %rc\n",
        ),
        _ => body_out.push_str("  ret i64 %r\n"),
    }
    body_out.push_str("}\n");
}

fn emit_store_c_abi(body_out: &mut String, step: usize, word_var: &str, ty: &Ty, global_ptr: &str) {
    let ct = c_abi_ty(ty);
    match ty {
        Ty::U8 | Ty::U16 | Ty::U32 => {
            let _ = writeln!(body_out, "  %st{step} = trunc i64 {word_var} to {ct}");
            let _ = writeln!(body_out, "  store {ct} %st{step}, ptr {global_ptr}");
        }
        Ty::Float => {
            let _ = writeln!(body_out, "  %st{step} = bitcast i64 {word_var} to double");
            let _ = writeln!(body_out, "  store double %st{step}, ptr {global_ptr}");
        }
        Ty::Float32 => {
            let _ = writeln!(body_out, "  %st32_{step} = trunc i64 {word_var} to i32");
            let _ = writeln!(body_out, "  %st{step} = bitcast i32 %st32_{step} to float");
            let _ = writeln!(body_out, "  store float %st{step}, ptr {global_ptr}");
        }
        _ => {
            let _ = writeln!(body_out, "  store i64 {word_var}, ptr {global_ptr}");
        }
    }
}

fn emit_unbox_init_value(body_out: &mut String, step: usize, boxed: &str, ty: &Ty) -> String {
    match ty {
        Ty::U8 => {
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 {boxed}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 255");
            format!("%uv{step}")
        }
        Ty::U16 => {
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 {boxed}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 65535");
            format!("%uv{step}")
        }
        Ty::U32 => {
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 {boxed}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 4294967295");
            format!("%uv{step}")
        }
        Ty::U64 | Ty::USize | Ty::Float => {
            let _ = writeln!(body_out, "  %up{step} = inttoptr i64 {boxed} to ptr");
            let _ = writeln!(
                body_out,
                "  %uf{step} = getelementptr i8, ptr %up{step}, i64 {}",
                layout::HEADER
            );
            let _ = writeln!(body_out, "  %uv{step} = load i64, ptr %uf{step}");
            format!("%uv{step}")
        }
        Ty::Float32 => {
            let _ = writeln!(body_out, "  %up{step} = inttoptr i64 {boxed} to ptr");
            let _ = writeln!(
                body_out,
                "  %uf{step} = getelementptr i8, ptr %up{step}, i64 {}",
                layout::HEADER
            );
            let _ = writeln!(body_out, "  %u32_{step} = load i32, ptr %uf{step}");
            let _ = writeln!(body_out, "  %uv{step} = zext i32 %u32_{step} to i64");
            format!("%uv{step}")
        }
        _ => boxed.to_owned(),
    }
}

/// Emit standalone LLVM IR for one module.
pub fn emit_exe_module(info: &ExeModuleInfo<'_>, world: &ExeWorld) -> String {
    emit_exe_module_with_refs(info, world).0
}

/// Emit standalone LLVM IR for one module along with the sorted, deduplicated public C symbol
/// names (`world.c_name`) of all external IR declarations referenced by this module (matching
/// `EmitC`'s `references` list for `abi.tsv` / `loaders.tsv` validation).
pub fn emit_exe_module_with_refs(info: &ExeModuleInfo<'_>, world: &ExeWorld) -> (String, Vec<String>) {
    let mut m = ModuleEmitter::new(world);
    let mut callees = Callees::default();
    let mut fdecls: Vec<(DeclHead, Code, ExeName)> = Vec::new();
    let mut ordered_decls: Vec<(ExeName, bool, Ty)> = Vec::new();
    let mut seen_names: FxHashSet<ExeName> = FxHashSet::default();
    let mut last_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
    for (i, &d) in info.decls.iter().enumerate() {
        let head = decode_head(d);
        last_idx.insert(ExeName::from_lean(head.name()), i);
    }

    let init_target_names: FxHashSet<&ExeName> = info
        .inits
        .iter()
        .filter(|e| e.init_fn.is_some())
        .map(|e| &e.decl)
        .collect();
    let mut ground_defs: Vec<String> = Vec::new();
    let mut ground_exports: Vec<(String, String)> = Vec::new();
    let mut ground_info: FxHashMap<ExeName, GroundInfo> = FxHashMap::default();
    let mut ground_aux_idx: usize = 0;

    let mut raw_decls: Vec<(DeclHead, Code, ExeName)> = Vec::new();
    for (i, &d) in info.decls.iter().enumerate() {
        let head = decode_head(d);
        let fname = ExeName::from_lean(head.name());
        if last_idx.get(&fname) != Some(&i) || !seen_names.insert(fname.clone()) {
            continue;
        }
        ordered_decls.push((fname.clone(), head.params.is_empty(), head.ret));
        if head.ext.is_some() {
            continue;
        }
        let code = decode_code(&head, &mut callees);
        raw_decls.push((head, code, fname));
    }

    // `Lean.IR.declMapExt` exports declarations sorted by `Name.quickLt`, not declaration order
    // (`IR/CompilerM.lean:91`), so e.g. `table` precedes `table._closed_0`. Run a fixed-point pass
    // over nullary reference-type declarations so every `SimpleGroundExpr` chain promotes regardless
    // of alphabetical order (`SimpleGroundExpr.lean` + `EmitC.lean:309-316`).
    let mut is_promoted = vec![false; raw_decls.len()];
    loop {
        let mut progress = false;
        for (idx, (head, code, fname)) in raw_decls.iter().enumerate() {
            if is_promoted[idx] || !head.params.is_empty() || !head.ret.is_obj() {
                continue;
            }
            let is_init_target = init_target_names.contains(fname);
            if is_init_target {
                continue;
            }
            if let Some(ground) = try_extract_ground(
                code,
                &callees.names,
                world,
                &m.static_ground,
                &ground_info,
            ) {
                let (sym, gi, defs) = emit_ground_ir(
                    fname,
                    ground,
                    &mut m,
                    &mut ground_aux_idx,
                );
                m.static_ground.insert(fname.clone(), sym.clone());
                ground_info.insert(fname.clone(), gi);
                ground_defs.extend(defs);
                let is_closed = info.closed_terms.contains(fname);
                if !is_closed {
                    ground_exports.push((world.c_name(fname), sym));
                }
                is_promoted[idx] = true;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }

    for (idx, (head, code, fname)) in raw_decls.into_iter().enumerate() {
        if is_promoted[idx] {
            continue;
        }
        if head.params.is_empty() {
            let is_init_target = init_target_names.contains(&fname);
            let is_closed = info.closed_terms.contains(&fname) && !is_init_target;
            if is_closed {
                m.local_closed_terms.insert(fname.clone(), head.ret);
            } else {
                m.defined_globals.insert(fname.clone(), head.ret);
            }
        } else {
            m.defined_fns.insert(fname.clone());
            m.local_ret_tys.insert(fname.clone(), head.ret);
        }
        fdecls.push((head, code, fname));
    }

    // Track `[init]` globals whose declaration itself is extern/empty so they still get an
    // exported global data symbol `@<world.c_name(decl)>`.
    for entry in &info.inits {
        if entry.init_fn.is_some() && !m.defined_globals.contains_key(&entry.decl) {
            let ty = world
                .nullary_ty(&entry.decl)
                .unwrap_or(Ty::Object);
            m.defined_globals.insert(entry.decl.clone(), ty);
        }
    }

    let mut body_out = String::with_capacity(16 * 1024);
    let mut defined_c_syms: FxHashSet<String> = FxHashSet::default();

    // Emit statically initialized exported pointers for non-closed simple ground declarations
    // (`EmitC.lean:315-316`: `LEAN_EXPORT const lean_object* l_foo = (const lean_object*)&l_foo_value;`).
    for (cname, gsym) in &ground_exports {
        if defined_c_syms.insert(cname.clone()) {
            let _ = writeln!(body_out, "@{cname} = constant ptr {gsym}, align 8");
        }
    }

    // Emit exported global data symbols for all remaining non-closed nullary decls and `[init]` targets.
    let mut sorted_globals: Vec<(&ExeName, &Ty)> = m.defined_globals.iter().collect();
    sorted_globals.sort_by(|a, b| a.0.cmp(b.0));
    for (gname, gty) in sorted_globals {
        let cname = world.c_name(gname);
        let ct = c_abi_ty(gty);
        let align = c_abi_align(gty);
        let init_lit = match gty {
            Ty::Float | Ty::Float32 => "0.0",
            _ => "0",
        };
        if defined_c_syms.insert(cname.clone()) {
            let _ = writeln!(body_out, "@{cname} = global {ct} {init_lit}, align {align}");
        }
    }

    // Emit once-cells + value slots for local closed terms (`EmitC.lean:481`).
    let mut sorted_closed: Vec<(&ExeName, &Ty)> = m.local_closed_terms.iter().collect();
    sorted_closed.sort_by(|a, b| a.0.cmp(b.0));
    for (cname, cty) in sorted_closed {
        let mang = cname.mangle("");
        let ct = c_abi_ty(cty);
        let align = c_abi_align(cty);
        let init_lit = match cty {
            Ty::Float | Ty::Float32 => "0.0",
            _ => "0",
        };
        let _ = writeln!(
            body_out,
            "@closed.{mang}.once = internal global {{ i32, i32 }} zeroinitializer, align 4"
        );
        let _ = writeln!(body_out, "@closed.{mang}.val = internal global {ct} {init_lit}, align {align}");
    }

    for (head, code, fname) in &fdecls {
        let nparams = head.params.len();
        let mut f = ExeFun {
            m: &mut m,
            me_name: fname,
            callees: &callees.names,
            code,
            nparams,
            ret_ty: head.ret,
            out: String::from("start:\n"),
            tmp: 0,
            label: 0,
            buf: 0,
            wide_tail: false,
        };
        f.emit_block(&code.body);
        for (j, jp) in code.jps.iter().enumerate() {
            f.begin(&format!("jp{j}"));
            f.emit_block(&jp.body);
        }
        let fn_body = f.out;
        let buf = f.buf;
        let wide_tail = f.wide_tail;

        let sym = if nparams == 0 {
            format!("@initval_{}", fname.mangle(""))
        } else {
            fn_sym(fname)
        };
        let linkage = if nparams == 0 { "internal " } else { "dso_local hidden " };
        let noinline = if wide_tail { "noinline " } else { "" };
        let mut params: Vec<String> = (0..nparams).map(|i| format!("i64 %a{i}")).collect();
        if exe_tail_padded(nparams) {
            params.push("i64 %pad".into());
        }
        let cc = exe_fn_cc(nparams);
        let rty = exe_fn_ret_ty(nparams, &head.ret);
        let _ = writeln!(
            body_out,
            "define {linkage}{cc}{rty} {sym}({}) {noinline}nounwind uwtable \"probe-stack\"=\"inline-asm\" {{\nentry:",
            params.join(", ")
        );
        for v in 0..code.nvars {
            let _ = writeln!(body_out, "  %v{v} = alloca i64");
        }
        if buf > 0 {
            let _ = writeln!(body_out, "  %buf = alloca [{buf} x i64]");
        }
        for (i, p) in code.params.iter().enumerate() {
            let _ = writeln!(body_out, "  store i64 %a{i}, ptr %v{p}");
        }
        let _ = writeln!(body_out, "  br label %start");
        body_out.push_str(&fn_body);
        body_out.push_str("}\n");

        // For local closed terms, emit the `ccc` init thunk `@closed.<m>.init`.
        if nparams == 0 && m.local_closed_terms.contains_key(fname) {
            let mang = fname.mangle("");
            let ct = c_abi_ty(&head.ret);
            let ret_decl = c_abi_ret_ty(&head.ret);
            let _ = writeln!(body_out, "define internal {ret_decl} @closed.{mang}.init() nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
            let _ = writeln!(body_out, "  %r = call i64 {sym}()");
            match head.ret {
                Ty::U8 | Ty::U16 | Ty::U32 => {
                    let _ = writeln!(body_out, "  %rc = trunc i64 %r to {ct}\n  ret {ct} %rc");
                }
                Ty::Float => body_out.push_str("  %rc = bitcast i64 %r to double\n  ret double %rc\n"),
                Ty::Float32 => body_out.push_str(
                    "  %r32 = trunc i64 %r to i32\n  %rc = bitcast i32 %r32 to float\n  ret float %rc\n",
                ),
                _ => body_out.push_str("  ret i64 %r\n"),
            }
            body_out.push_str("}\n");
        }

        // Emit public C-ABI entry `@<world.c_name(fname)>` matching `EmitC.lean:942-964`.
        if nparams >= 1 {
            let cname = world.c_name(fname);
            if defined_c_syms.insert(cname.clone()) {
                emit_public_c_wrapper(&mut body_out, &mut m.shims, fname, &cname, head);
            }
        }
    }

    // Emit any additional `@[export]` symbols.
    for (decl_name, c_export) in &info.exports {
        if defined_c_syms.contains(c_export) {
            continue;
        }
        if let Some((head, _, _)) = fdecls.iter().find(|(_, _, n)| n == decl_name)
            && !head.params.is_empty()
        {
            defined_c_syms.insert(c_export.clone());
            emit_public_c_wrapper(&mut body_out, &mut m.shims, decl_name, c_export, head);
        }
    }

    // Emit strictly `internal` `@c_<mangle>` adapters for non-boxed or extern closure targets.
    let empty_code = Code {
        params: Vec::new(),
        nvars: 0,
        jps: Vec::new(),
        body: Block {
            instrs: Vec::new(),
            term: Box::new(Term::Unreachable),
        },
    };
    for (callee, arity, is_lean_tail) in m.private_ccc_wrappers.clone() {
        let csym = private_ccc_sym(&callee);
        if is_lean_tail {
            let sym = fn_sym(&callee);
            let mut tail_args: Vec<String> = (0..arity).map(|i| format!("i64 %a{i}")).collect();
            if exe_tail_padded(arity) {
                tail_args.push("i64 0".into());
            }
            if arity <= 16 {
                let cparams: String = (0..arity)
                    .map(|i| format!("i64 %a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(body_out, "define internal i64 {csym}({cparams}) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
            } else {
                let _ = writeln!(body_out, "define internal i64 {csym}(ptr %args) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
                for i in 0..arity {
                    let _ = writeln!(body_out, "  %p{i} = getelementptr i64, ptr %args, i64 {i}");
                    let _ = writeln!(body_out, "  %a{i} = load i64, ptr %p{i}");
                }
            }
            let callee_ret = m.fn_ret_ty(&callee);
            let rty = exe_fn_ret_ty(arity, &callee_ret);
            if exe_tail_shimmed(tail_args.len()) {
                m.shims.insert(tail_args.len());
                let _ = writeln!(
                    body_out,
                    "  %r = call i64 @leap.exe.tshim.{}(ptr {sym}, {})",
                    tail_args.len(),
                    tail_args.join(", ")
                );
                body_out.push_str("  ret i64 %r\n}\n");
            } else {
                let cc = exe_fn_cc(arity);
                let tail_kw = if cc.is_empty() && rty == "i64" { "tail " } else { "" };
                let _ = writeln!(
                    body_out,
                    "  %r = {tail_kw}call {cc}{rty} {sym}({})",
                    tail_args.join(", ")
                );
                match rty {
                    "i8" | "i16" | "i32" => {
                        let _ = writeln!(body_out, "  %rw = zext {rty} %r to i64\n  ret i64 %rw\n}}");
                    }
                    "float" => body_out.push_str(
                        "  %rb = bitcast float %r to i32\n  %rw = zext i32 %rb to i64\n  ret i64 %rw\n}\n",
                    ),
                    "double" => body_out.push_str("  %rw = bitcast double %r to i64\n  ret i64 %rw\n}\n"),
                    _ => body_out.push_str("  ret i64 %r\n}\n"),
                }
            }
        } else if let Some(sig) = world.c_extern(&callee) {
            let mut f = ExeFun {
                m: &mut m,
                me_name: &callee,
                callees: &[],
                code: &empty_code,
                nparams: arity,
                ret_ty: Ty::Object,
                out: String::new(),
                tmp: 0,
                label: 0,
                buf: 0,
                wide_tail: false,
            };
            let mut vs = Vec::with_capacity(arity);
            if arity <= 16 {
                let cparams: String = (0..arity)
                    .map(|i| format!("i64 %a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(body_out, "define internal i64 {csym}({cparams}) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{\nentry:");
                for i in 0..arity {
                    vs.push(format!("%a{i}"));
                }
            } else {
                let _ = writeln!(body_out, "define internal i64 {csym}(ptr %args) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{\nentry:");
                for i in 0..arity {
                    let _ = writeln!(body_out, "  %p{i} = getelementptr i64, ptr %args, i64 {i}");
                    let _ = writeln!(body_out, "  %a{i} = load i64, ptr %p{i}");
                    vs.push(format!("%a{i}"));
                }
            }
            let r = f.call_c_extern(&callee, &sig, &vs, false);
            f.line(&format!("ret i64 {r}"));
            if f.buf > 0 {
                let _ = writeln!(body_out, "  %buf = alloca [{} x i64]", f.buf);
            }
            body_out.push_str(&f.out);
            body_out.push_str("}\n");
        }
    }

    // Record static local callee edges for every declaration in this module so module
    // initialization can initialize pure non-closed nullary globals (such as compiler-generated
    // `___boxed__const__N` constants) before any init hook or other global that references them.
    fn collect_block_callees(blk: &Block, callees: &[ExeName], out: &mut Vec<ExeName>) {
        for ins in &blk.instrs {
            if let Instr::VDecl(_, _, expr) = ins {
                match expr {
                    Expr::Fap(k, _) | Expr::Pap(k, _) => {
                        if let Some(name) = callees.get(*k as usize) {
                            out.push(name.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Term::Case(_, _, _, alts) = &*blk.term {
            for (_, _, sub) in alts {
                collect_block_callees(sub, callees, out);
            }
        }
    }
    let mut local_deps: FxHashMap<ExeName, Vec<ExeName>> = FxHashMap::default();
    let mut local_decl_set: FxHashSet<ExeName> = FxHashSet::default();
    for (_, _, fname) in &fdecls {
        local_decl_set.insert(fname.clone());
    }
    for (_, code, fname) in &fdecls {
        let mut deps = Vec::new();
        collect_block_callees(&code.body, &callees.names, &mut deps);
        for jp in &code.jps {
            collect_block_callees(&jp.body, &callees.names, &mut deps);
        }
        deps.retain(|d| local_decl_set.contains(d));
        local_deps.insert(fname.clone(), deps);
    }
    let init_target_set: FxHashSet<ExeName> = info
        .inits
        .iter()
        .filter(|e| e.init_fn.is_some())
        .map(|e| e.decl.clone())
        .collect();

    // Emit exact `EmitC.lean:987-1095` module initializer(s).
    let mut declared_imp_inits: BTreeSet<String> = BTreeSet::new();
    let is_lean_mod = info.module_name.is_in_namespace("Lean");
    let emit_init_ok_return = |out: &mut String| {
        let _ = writeln!(out, "ret_ok:");
        let _ = writeln!(out, "  %okp = call noalias ptr @lean_alloc_small_object_core(i32 16)");
        let hdr = 1u64 | (16u64 << 32) | (1u64 << 48); // rc=1, cs_sz=16, other=1, tag=0
        let _ = writeln!(out, "  store i64 {hdr}, ptr %okp, align 8");
        let _ = writeln!(out, "  %ok0 = getelementptr i8, ptr %okp, i64 {}", layout::ctor_word(0));
        let _ = writeln!(out, "  store i64 1, ptr %ok0");
        let _ = writeln!(out, "  %ok = ptrtoint ptr %okp to i64");
        let _ = writeln!(out, "  ret i64 %ok\n}}");
    };

    let mut emit_phase_init = |phase: InitPhase, body_out: &mut String| {
        let init_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), phase);
        let phase_tag = match phase {
            InitPhase::All => "all",
            InitPhase::Runtime => "rt",
            InitPhase::Comptime => "ct",
        };
        let guard_sym = format!("@_G_{phase_tag}_{}", info.module_name.mangle(""));
        let _ = writeln!(body_out, "{guard_sym} = internal global i8 0, align 1");
        let _ = writeln!(body_out, "define dso_local i64 {init_sym}(i8 zeroext %builtin) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(body_out, "entry:");
        let _ = writeln!(body_out, "  %done = load i8, ptr {guard_sym}");
        let _ = writeln!(body_out, "  %is_done = icmp ne i8 %done, 0");
        let _ = writeln!(body_out, "  br i1 %is_done, label %ret_ok, label %run");
        let _ = writeln!(body_out, "run:");
        let _ = writeln!(body_out, "  store i8 1, ptr {guard_sym}");

        // Runtime / Lean initialization (`EmitC.lean:1027-1035`).
        if phase != InitPhase::Comptime {
            if info.uses_lean_pkg && !is_lean_mod {
                let _ = writeln!(body_out, "  call void @lean_initialize()");
            } else {
                let _ = writeln!(body_out, "  call void @lean_initialize_runtime_module()");
            }
        }

        let mut step = 0usize;
        for imp in &info.imports {
            if phase != InitPhase::All && imp.is_meta != (phase == InitPhase::Comptime) {
                continue;
            }
            let imp_is_mod = world.module_is_module(&imp.module);
            let imp_phase = if !imp_is_mod || phase == InitPhase::All {
                InitPhase::All
            } else if imp.is_meta {
                InitPhase::Runtime
            } else {
                phase
            };
            let imp_fn = init_fn_sym(&imp.module, imp.pkg.as_deref(), imp_phase);
            declared_imp_inits.insert(imp_fn.clone());
            let ok_lbl = format!("imp_ok_{step}");
            let err_lbl = format!("imp_err_{step}");
            let _ = writeln!(body_out, "  %ir{step} = call i64 {imp_fn}(i8 zeroext %builtin)");
            let _ = writeln!(body_out, "  %ip{step} = inttoptr i64 %ir{step} to ptr");
            let _ = writeln!(
                body_out,
                "  %itp{step} = getelementptr i8, ptr %ip{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %it{step} = load i8, ptr %itp{step}");
            let _ = writeln!(body_out, "  %iok{step} = icmp eq i8 %it{step}, 0");
            let _ = writeln!(body_out, "  br i1 %iok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret i64 %ir{step}");
            let _ = writeln!(body_out, "{ok_lbl}:\n  call void @lean_dec(i64 %ir{step})");
            step += 1;
        }

        let is_builtin = phase != InitPhase::Comptime;
        let emit_io_init_call = |target_fn: &ExeName, m: &mut ModuleEmitter<'_>| -> String {
            if let Some(sig) = m.world.c_extern(target_fn) {
                let c_sym = match &sig.kind {
                    ExternEntryKind::Standard(s) => s.clone(),
                    _ => m.world.c_name(target_fn),
                };
                m.declare_c(&c_sym, &format!("declare i64 @{c_sym}() nounwind"));
                format!("call i64 @{c_sym}()")
            } else if m.world.is_stock_core_decl(target_fn) {
                let c_sym = m.world.c_name(target_fn);
                m.declare_c(&c_sym, &format!("declare i64 @{c_sym}() nounwind"));
                format!("call i64 @{c_sym}()")
            } else {
                if !m.defined_fns.contains(target_fn) {
                    m.extern_fn_decls.insert((target_fn.clone(), 1));
                }
                format!("call i64 {}(i64 1)", fn_sym(target_fn))
            }
        };

        // Emit `[builtin_init]` / `[init]` hooks in exact source order (`info.inits`, merged from
        // `preserveOrder := true` `builtinInitAttr`/`regularInitAttr` via `declRangeExt`). Before
        // running each hook (and for any remaining pure non-closed nullary global), DFS-initialize
        // any pure non-closed nullary globals reachable from it so alphabetically-sorted
        // `declMapExt` entries (e.g. `___boxed__const__1`) are always initialized before use.
        let mut visited_pure: FxHashSet<ExeName> = FxHashSet::default();
        let mut emitted_pure: FxHashSet<ExeName> = FxHashSet::default();
        #[allow(clippy::too_many_arguments)]
        fn visit_pure_globals(
            name: &ExeName,
            phase: InitPhase,
            info: &ExeModuleInfo<'_>,
            world: &ExeWorld,
            m: &ModuleEmitter<'_>,
            init_target_set: &FxHashSet<ExeName>,
            local_deps: &FxHashMap<ExeName, Vec<ExeName>>,
            visited: &mut FxHashSet<ExeName>,
            emitted: &mut FxHashSet<ExeName>,
            step: &mut usize,
            body_out: &mut String,
        ) {
            if !visited.insert(name.clone()) {
                return;
            }
            if let Some(deps) = local_deps.get(name) {
                for dep in deps {
                    visit_pure_globals(
                        dep,
                        phase,
                        info,
                        world,
                        m,
                        init_target_set,
                        local_deps,
                        visited,
                        emitted,
                        step,
                        body_out,
                    );
                }
            }
            if phase != InitPhase::All && (phase == InitPhase::Comptime) != info.meta_decls.contains(name) {
                return;
            }
            if init_target_set.contains(name)
                || m.local_closed_terms.contains_key(name)
                || m.static_ground.contains_key(name)
            {
                return;
            }
            let Some(&ret_ty) = m.defined_globals.get(name) else {
                return;
            };
            if !emitted.insert(name.clone()) {
                return;
            }
            let val_fn = format!("@initval_{}", name.mangle(""));
            let g = public_c_sym(world, name);
            let s = *step;
            let _ = writeln!(body_out, "  %zv{s} = call i64 {val_fn}()");
            if ret_ty.is_obj() {
                let _ = writeln!(body_out, "  call void @lean_mark_persistent(i64 %zv{s})");
            }
            emit_store_c_abi(body_out, s, &format!("%zv{s}"), &ret_ty, &g);
            *step += 1;
        }

        let mut emitted_inits: FxHashSet<&ExeName> = FxHashSet::default();
        for entry in &info.inits {
            if entry.is_builtin && !is_builtin {
                continue;
            }
            if phase != InitPhase::All
                && (phase == InitPhase::Comptime) != info.meta_decls.contains(&entry.decl)
            {
                continue;
            }
            if !emitted_inits.insert(&entry.decl) {
                continue;
            }
            let target_fn = entry.init_fn.as_ref().unwrap_or(&entry.decl);
            visit_pure_globals(
                target_fn,
                phase,
                info,
                world,
                &m,
                &init_target_set,
                &local_deps,
                &mut visited_pure,
                &mut emitted_pure,
                &mut step,
                body_out,
            );
            let call_expr = emit_io_init_call(target_fn, &mut m);
            let ok_lbl = format!("init_ok_{step}");
            let err_lbl = format!("init_err_{step}");
            let _ = writeln!(body_out, "  %xr{step} = {call_expr}");
            let _ = writeln!(body_out, "  %xp{step} = inttoptr i64 %xr{step} to ptr");
            let _ = writeln!(
                body_out,
                "  %xtp{step} = getelementptr i8, ptr %xp{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %xt{step} = load i8, ptr %xtp{step}");
            let _ = writeln!(body_out, "  %xok{step} = icmp eq i8 %xt{step}, 0");
            let _ = writeln!(body_out, "  br i1 %xok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret i64 %xr{step}");
            let _ = writeln!(body_out, "{ok_lbl}:");
            if entry.init_fn.is_some() {
                let gty = m.defined_globals.get(&entry.decl).copied().unwrap_or(Ty::Object);
                let g = public_c_sym(world, &entry.decl);
                let _ = writeln!(
                    body_out,
                    "  %xfp{step} = getelementptr i8, ptr %xp{step}, i64 {}",
                    layout::ctor_word(0)
                );
                let _ = writeln!(body_out, "  %xv{step} = load i64, ptr %xfp{step}");
                if gty.is_obj() {
                    let _ = writeln!(body_out, "  call void @lean_mark_persistent(i64 %xv{step})");
                    emit_store_c_abi(body_out, step, &format!("%xv{step}"), &gty, &g);
                } else {
                    let uv = emit_unbox_init_value(body_out, step, &format!("%xv{step}"), &gty);
                    emit_store_c_abi(body_out, step, &uv, &gty, &g);
                }
            }
            let _ = writeln!(body_out, "  call void @lean_dec(i64 %xr{step})");
            step += 1;
        }

        // Initialize any remaining pure non-closed nullary globals in topological dependency order.
        for (dname, is_nullary, _) in &ordered_decls {
            if *is_nullary {
                visit_pure_globals(
                    dname,
                    phase,
                    info,
                    world,
                    &m,
                    &init_target_set,
                    &local_deps,
                    &mut visited_pure,
                    &mut emitted_pure,
                    &mut step,
                    body_out,
                );
            }
        }

        let _ = writeln!(body_out, "  br label %ret_ok");
        emit_init_ok_return(body_out);
    };

    if info.is_module {
        emit_phase_init(InitPhase::Runtime, &mut body_out);
        emit_phase_init(InitPhase::Comptime, &mut body_out);
        let all_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::All);
        let rt_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::Runtime);
        let ct_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::Comptime);
        let guard_sym = format!("@_G_all_{}", info.module_name.mangle(""));
        let _ = writeln!(body_out, "{guard_sym} = internal global i8 0, align 1");
        let _ = writeln!(body_out, "define dso_local i64 {all_sym}(i8 zeroext %builtin) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(body_out, "entry:");
        let _ = writeln!(body_out, "  %done = load i8, ptr {guard_sym}");
        let _ = writeln!(body_out, "  %is_done = icmp ne i8 %done, 0");
        let _ = writeln!(body_out, "  br i1 %is_done, label %ret_ok, label %run");
        let _ = writeln!(body_out, "run:");
        let _ = writeln!(body_out, "  store i8 1, ptr {guard_sym}");
        let mut step = 0usize;
        for imp in &info.imports {
            let imp_fn = init_fn_sym(&imp.module, imp.pkg.as_deref(), InitPhase::All);
            declared_imp_inits.insert(imp_fn.clone());
            let ok_lbl = format!("limp_ok_{step}");
            let err_lbl = format!("limp_err_{step}");
            let _ = writeln!(body_out, "  %lir{step} = call i64 {imp_fn}(i8 zeroext %builtin)");
            let _ = writeln!(body_out, "  %lip{step} = inttoptr i64 %lir{step} to ptr");
            let _ = writeln!(
                body_out,
                "  %litp{step} = getelementptr i8, ptr %lip{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %lit{step} = load i8, ptr %litp{step}");
            let _ = writeln!(body_out, "  %liok{step} = icmp eq i8 %lit{step}, 0");
            let _ = writeln!(body_out, "  br i1 %liok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret i64 %lir{step}");
            let _ = writeln!(body_out, "{ok_lbl}:\n  call void @lean_dec(i64 %lir{step})");
            step += 1;
        }
        for phase_fn in [&rt_sym, &ct_sym] {
            let ok_lbl = format!("lph_ok_{step}");
            let err_lbl = format!("lph_err_{step}");
            let _ = writeln!(body_out, "  %lpr{step} = call i64 {phase_fn}(i8 zeroext %builtin)");
            let _ = writeln!(body_out, "  %lpp{step} = inttoptr i64 %lpr{step} to ptr");
            let _ = writeln!(
                body_out,
                "  %lptp{step} = getelementptr i8, ptr %lpp{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %lpt{step} = load i8, ptr %lptp{step}");
            let _ = writeln!(body_out, "  %lpok{step} = icmp eq i8 %lpt{step}, 0");
            let _ = writeln!(body_out, "  br i1 %lpok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret i64 %lpr{step}");
            let _ = writeln!(body_out, "{ok_lbl}:\n  call void @lean_dec(i64 %lpr{step})");
            step += 1;
        }
        let _ = writeln!(body_out, "  br label %ret_ok");
        emit_init_ok_return(&mut body_out);
    } else {
        emit_phase_init(InitPhase::All, &mut body_out);
    }

    // Emit C `run_main` and `int main(int argc, char **argv)` matching stock `EmitC.lean:1098-1155`.
    if let Some((arity, ret_u32)) = info.main_info {
        let root_init_phase = if info.is_module {
            InitPhase::Runtime
        } else {
            InitPhase::All
        };
        let root_init = init_fn_sym(&info.module_name, info.pkg.as_deref(), root_init_phase);
        let main_name = ExeName::from_strs(&["main"]);
        let main_c = public_c_sym(world, &main_name);
        if !m.defined_fns.contains(&main_name) {
            m.extern_public_c_decls.insert(main_c.clone());
        }
        // `run_main(int argc, char **argv)`
        let _ = writeln!(body_out, "define internal i64 @run_main(i32 %argc, ptr %argv) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(body_out, "entry:");
        if arity == 2 {
            // Build `List String` in reverse from `argv[argc - 1]` down to `argv[1]`.
            let _ = writeln!(body_out, "  br label %loop");
            let _ = writeln!(body_out, "loop:");
            let _ = writeln!(body_out, "  %i = phi i32 [ %argc, %entry ], [ %i1, %step ]");
            let _ = writeln!(body_out, "  %acc = phi i64 [ 1, %entry ], [ %cell, %step ]");
            let _ = writeln!(body_out, "  %more = icmp sgt i32 %i, 1");
            let _ = writeln!(body_out, "  br i1 %more, label %step, label %call_main");
            let _ = writeln!(body_out, "step:");
            let _ = writeln!(body_out, "  %i1 = sub i32 %i, 1");
            let _ = writeln!(body_out, "  %i64 = sext i32 %i1 to i64");
            let _ = writeln!(body_out, "  %argp = getelementptr ptr, ptr %argv, i64 %i64");
            let _ = writeln!(body_out, "  %cstr = load ptr, ptr %argp");
            let _ = writeln!(body_out, "  %str = call i64 @lean_mk_string(ptr %cstr)");
            let _ = writeln!(body_out, "  %np = call noalias ptr @lean_alloc_small_object_core(i32 24)");
            let cons_hdr = 1u64 | (24u64 << 32) | (2u64 << 48) | (1u64 << 56);
            let _ = writeln!(body_out, "  store i64 {cons_hdr}, ptr %np, align 8");
            let _ = writeln!(body_out, "  %f0 = getelementptr i8, ptr %np, i64 {}", layout::ctor_word(0));
            let _ = writeln!(body_out, "  store i64 %str, ptr %f0");
            let _ = writeln!(body_out, "  %f1 = getelementptr i8, ptr %np, i64 {}", layout::ctor_word(1));
            let _ = writeln!(body_out, "  store i64 %acc, ptr %f1");
            let _ = writeln!(body_out, "  %cell = ptrtoint ptr %np to i64");
            let _ = writeln!(body_out, "  br label %loop");
            let _ = writeln!(body_out, "call_main:");
            let _ = writeln!(body_out, "  %res = call i64 {main_c}(i64 %acc)");
            let _ = writeln!(body_out, "  ret i64 %res\n}}");
        } else {
            let _ = writeln!(body_out, "  %res = call i64 {main_c}()");
            let _ = writeln!(body_out, "  ret i64 %res\n}}");
        }

        // `int main(int argc, char **argv)`
        let _ = writeln!(body_out, "define dso_local i32 @main(i32 %argc, ptr %argv) nounwind uwtable \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(body_out, "entry:");
        let _ = writeln!(body_out, "  %argv1 = call ptr @lean_setup_args(i32 %argc, ptr %argv)");
        let _ = writeln!(body_out, "  %res0 = call i64 {root_init}(i8 zeroext 1)");
        let _ = writeln!(body_out, "  call void @lean_io_mark_end_initialization()");
        let _ = writeln!(body_out, "  %p0 = inttoptr i64 %res0 to ptr");
        let _ = writeln!(body_out, "  %tp0 = getelementptr i8, ptr %p0, i64 {}", layout::TAG);
        let _ = writeln!(body_out, "  %t0 = load i8, ptr %tp0");
        let _ = writeln!(body_out, "  %ok0 = icmp eq i8 %t0, 0");
        let _ = writeln!(body_out, "  br i1 %ok0, label %run, label %after");
        let _ = writeln!(body_out, "run:");
        let _ = writeln!(body_out, "  call void @lean_dec(i64 %res0)");
        let _ = writeln!(body_out, "  call void @lean_init_task_manager()");
        let _ = writeln!(body_out, "  %res1 = call i64 @lean_run_main(ptr @run_main, i32 %argc, ptr %argv1)");
        let _ = writeln!(body_out, "  br label %after");
        let _ = writeln!(body_out, "after:");
        let _ = writeln!(body_out, "  %res = phi i64 [ %res0, %entry ], [ %res1, %run ]");
        let _ = writeln!(body_out, "  call void @lean_finalize_task_manager()");
        let _ = writeln!(body_out, "  %pf = inttoptr i64 %res to ptr");
        let _ = writeln!(body_out, "  %tpf = getelementptr i8, ptr %pf, i64 {}", layout::TAG);
        let _ = writeln!(body_out, "  %tf = load i8, ptr %tpf");
        let _ = writeln!(body_out, "  %okf = icmp eq i8 %tf, 0");
        let _ = writeln!(body_out, "  br i1 %okf, label %exit_ok, label %exit_err");
        let _ = writeln!(body_out, "exit_ok:");
        if ret_u32 {
            let _ = writeln!(body_out, "  %vp = getelementptr i8, ptr %pf, i64 {}", layout::ctor_word(0));
            let _ = writeln!(body_out, "  %val = load i64, ptr %vp");
            let _ = writeln!(body_out, "  %unb = lshr i64 %val, 1");
            let _ = writeln!(body_out, "  %code = trunc i64 %unb to i32");
            let _ = writeln!(body_out, "  call void @lean_dec(i64 %res)");
            let _ = writeln!(body_out, "  ret i32 %code");
        } else {
            let _ = writeln!(body_out, "  call void @lean_dec(i64 %res)");
            let _ = writeln!(body_out, "  ret i32 0");
        }
        let _ = writeln!(body_out, "exit_err:");
        let _ = writeln!(body_out, "  call void @lean_io_result_show_error(i64 %res)");
        let _ = writeln!(body_out, "  call void @lean_dec(i64 %res)");
        let _ = writeln!(body_out, "  ret i32 1\n}}");
    }

    // Emit tail shims if any.
    for &w in &m.shims {
        body_out.push_str(&tail_shim_def(w));
    }

    // Assemble complete LLVM IR module (prelude + declarations + globals + functions).
    let mut out = String::with_capacity(body_out.len() + 8192);
    out.push_str(&exe_prelude());

    // Imported module init declarations.
    for imp_fn in &declared_imp_inits {
        let _ = writeln!(out, "declare i64 {imp_fn}(i8 zeroext) nounwind");
    }
    // External compiled Lean function declarations.
    for (name, arity) in &m.extern_fn_decls {
        let mut ps: Vec<&str> = vec!["i64"; *arity];
        if exe_tail_padded(*arity) {
            ps.push("i64");
        }
        let cc = exe_fn_cc(*arity);
        let rty = exe_fn_ret_ty(*arity, &m.fn_ret_ty(name));
        let _ = writeln!(
            out,
            "declare dso_local hidden {cc}{rty} {}({}) nounwind",
            fn_sym(name),
            ps.join(", ")
        );
    }
    // External public C-ABI declarations (not already declared with exact signature in `extern_c_decls`).
    for sym in &m.extern_public_c_decls {
        let bare = sym.strip_prefix('@').unwrap_or(sym);
        if defined_c_syms.contains(bare) || m.extern_c_decls.contains_key(bare) {
            continue;
        }
        let _ = writeln!(out, "declare i64 {sym}(...) nounwind");
    }
    // External global data declarations.
    for (sym, ct) in &m.extern_global_decls {
        let bare = sym.strip_prefix('@').unwrap_or(sym);
        if defined_c_syms.contains(bare) {
            continue;
        }
        let _ = writeln!(out, "{sym} = external global {ct}");
    }
    // Exact C extern declarations (sorted for deterministic LLVM IR & object hashing).
    let mut sorted_c_decls: Vec<(&String, &String)> = m.extern_c_decls.iter().collect();
    sorted_c_decls.sort_by(|a, b| a.0.cmp(b.0));
    let prelude_syms: FxHashSet<&str> = [
        "mi_malloc_small",
        "mi_malloc",
        "mi_free",
        "lean_alloc_small_object_core",
        "lean_alloc_object",
        "lean_free_object",
        "lean_inc_heartbeat",
        "lean_inc_ref_huge_n",
        "lean_dec_ref_cold",
        "lean_mark_persistent",
        "lean_cstr_to_nat",
        "lean_mk_string",
        "lean_internal_panic",
        "lean_internal_panic_unreachable",
        "lean_internal_panic_out_of_memory",
        "lean_setup_args",
        "lean_initialize",
        "lean_initialize_runtime_module",
        "lean_io_mark_end_initialization",
        "lean_init_task_manager",
        "lean_run_main",
        "lean_finalize_task_manager",
        "lean_io_result_show_error",
        "lean_obj_once_cold",
        "lean_uint8_once_cold",
        "lean_uint16_once_cold",
        "lean_uint32_once_cold",
        "lean_uint64_once_cold",
        "lean_usize_once_cold",
        "lean_float32_once_cold",
        "lean_float_once_cold",
        "lean_apply_n",
        "llvm.memset.p0.i64",
        "llvm.fabs.f64",
        "llvm.sqrt.f64",
        "llvm.umul.with.overflow.i64",
    ]
    .into_iter()
    .collect();
    for (c_sym, decl) in sorted_c_decls {
        if defined_c_syms.contains(c_sym) || prelude_syms.contains(c_sym.as_str()) {
            continue;
        }
        out.push_str(decl);
        out.push('\n');
    }

    // Static persistent `lean_string_object` literals in `.rodata`
    // (`EmitC.lean:325`: m_rc = 0, m_cs_sz = 0, m_other = 0, m_tag = 249).
    for (id, s) in m.str_lits.iter().enumerate() {
        let bytes = s.as_bytes();
        let sz_with_nul = bytes.len() + 1;
        let char_len = s.chars().count();
        let mut with_nul = Vec::with_capacity(sz_with_nul);
        with_nul.extend_from_slice(bytes);
        with_nul.push(0);
        let _ = writeln!(
            out,
            "@str.{id} = private unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, i64, [{sz_with_nul} x i8] }} {{ i32 0, i16 0, i8 0, i8 249, i64 {sz_with_nul}, i64 {sz_with_nul}, i64 {char_len}, [{sz_with_nul} x i8] c\"{}\" }}, align 8",
            bytes_lit(&with_nul)
        );
    }
    // Local static simple ground declarations (`SimpleGroundExpr.lean` / `EmitC.lean:309`).
    for def in &ground_defs {
        out.push_str(def);
        out.push('\n');
    }
    // Static big-Nat once cells + init thunks using stock `lean_obj_once_cold` + `lean_cstr_to_nat`.
    for (id, dec) in m.nat_lits.iter().enumerate() {
        let mut with_nul = dec.as_bytes().to_vec();
        with_nul.push(0);
        let _ = writeln!(
            out,
            "@nat.str.{id} = private unnamed_addr constant [{} x i8] c\"{}\"",
            with_nul.len(),
            bytes_lit(&with_nul)
        );
        let _ = writeln!(out, "@nat.once.{id} = private global {{ i32, i32 }} zeroinitializer, align 4");
        let _ = writeln!(out, "@nat.val.{id} = private global i64 0, align 8");
        let _ = writeln!(
            out,
            "define internal i64 @nat.init.{id}() nounwind uwtable \"probe-stack\"=\"inline-asm\" {{\n  %r = call i64 @lean_cstr_to_nat(ptr @nat.str.{id})\n  ret i64 %r\n}}"
        );
    }
    // Static persistent 0-capture `lean_closure_object`s (`m_rc = 0, m_cs_sz = 24, m_tag = 245, fixed = 0`).
    for (id, (_, arity, csym)) in m.static_paps.iter().enumerate() {
        let _ = writeln!(
            out,
            "@pap.{id} = private unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32 }} {{ i32 0, i16 24, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 0, i32 0 }}, align 8"
        );
    }

    out.push_str(&body_out);
    let mut ir_refs: Vec<String> = callees
        .names
        .iter()
        .filter(|n| !local_decl_set.contains(*n))
        .map(|n| world.c_name(n))
        .collect();
    ir_refs.sort();
    ir_refs.dedup();
    (out, ir_refs)
}

#[derive(Clone)]
enum GroundArg {
    Tagged(u64),
    Sym { decl: Option<ExeName>, sym: String },
}

impl GroundArg {
    fn to_ll_ptr(&self) -> String {
        match self {
            GroundArg::Tagged(v) => format!("ptr inttoptr (i64 {} to ptr)", (v << 1) | 1),
            GroundArg::Sym { sym, .. } => format!("ptr {sym}"),
        }
    }
}

enum GroundVal {
    Arg(GroundArg),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    USize(u64),
    Arr(Vec<GroundArg>, usize),
}

#[derive(Clone)]
enum GroundInfo {
    String(String),
    Name(u64),
    ByteElems(Vec<u8>),
    Other,
}

enum GroundObj {
    String(String),
    Ctor {
        cidx: u8,
        objs: Vec<GroundArg>,
        usizes: Vec<u64>,
        scalars: Vec<u8>,
        name_hash: Option<u64>,
    },
    NameChain(Vec<(String, u64)>),
    Pap {
        callee: ExeName,
        arity: u16,
        fixed: Vec<GroundArg>,
    },
    Array(Vec<GroundArg>),
    ByteArray(Vec<u8>),
    Ref {
        sym: String,
        info: GroundInfo,
    },
}

fn nat_lit_u64(n: Ref<'_, lean_rt::view::Nat>) -> Option<u64> {
    if let Some(k) = n.small() {
        Some(k as u64)
    } else {
        let big = n.big();
        if big.bits() <= 64 {
            Some(big.iter_u64_digits().next().unwrap_or(0))
        } else {
            None
        }
    }
}

fn ground_arg_from_ir(arg: &Arg, vars: &FxHashMap<u32, GroundVal>) -> Option<GroundArg> {
    match arg {
        Arg::Erased => Some(GroundArg::Tagged(0)),
        Arg::Var(x) => match vars.get(x)? {
            GroundVal::Arg(a) => Some(a.clone()),
            _ => None,
        },
    }
}

fn ground_name_hash(arg: &GroundArg, info: &FxHashMap<ExeName, GroundInfo>) -> Option<u64> {
    match arg {
        GroundArg::Tagged(0) => Some(1723),
        GroundArg::Sym { decl: Some(d), .. } => match info.get(d)? {
            GroundInfo::Name(h) => Some(*h),
            _ => None,
        },
        _ => None,
    }
}

fn ground_str_arg<'a>(
    arg: &Arg,
    vars: &FxHashMap<u32, GroundVal>,
    info: &'a FxHashMap<ExeName, GroundInfo>,
) -> Option<(String, &'a str)> {
    let GroundArg::Sym {
        decl: Some(d),
        sym,
    } = ground_arg_from_ir(arg, vars)?
    else {
        return None;
    };
    match info.get(&d)? {
        GroundInfo::String(s) => Some((sym, s.as_str())),
        _ => None,
    }
}

/// Detect whether a nullary declaration body matches Lean 4.37's `SimpleGroundExpr` so it can be
/// emitted directly into `.rodata` without runtime allocation, heartbeats, or once-cell overhead.
fn try_extract_ground(
    code: &Code,
    callees: &[ExeName],
    world: &ExeWorld,
    static_ground: &FxHashMap<ExeName, String>,
    ground_info: &FxHashMap<ExeName, GroundInfo>,
) -> Option<GroundObj> {
    if !code.jps.is_empty() {
        return None;
    }
    let Term::Ret(Arg::Var(ret_v)) = *code.body.term else {
        return None;
    };
    let instrs = &code.body.instrs;
    let tail_is_only_persistent_inc = |from: usize| -> bool {
        instrs[from..]
            .iter()
            .all(|ins| matches!(ins, Instr::Inc(_, _, true)))
    };

    let mut vars: FxHashMap<u32, GroundVal> = FxHashMap::default();
    let mut i = 0usize;
    while i < instrs.len() {
        match &instrs[i] {
            Instr::Inc(_, _, true) => {
                i += 1;
            }
            Instr::VDecl(v, ty, expr) => {
                let is_final = *v == ret_v && tail_is_only_persistent_inc(i + 1);
                match expr {
                    Expr::Lit(Lit::Str(s)) => {
                        if is_final {
                            return Some(GroundObj::String(s.as_str().to_owned()));
                        }
                        return None;
                    }
                    Expr::Lit(Lit::Num(n)) => {
                        let k = nat_lit_u64(*n)?;
                        if is_final {
                            return None;
                        }
                        let val = match ty {
                            Ty::Tagged | Ty::Object | Ty::TObject if k <= MAX_SMALL_NAT => {
                                GroundVal::Arg(GroundArg::Tagged(k))
                            }
                            Ty::U8 => GroundVal::U8(k as u8),
                            Ty::U16 => GroundVal::U16(k as u16),
                            Ty::U32 => GroundVal::U32(k as u32),
                            Ty::U64 => GroundVal::U64(k),
                            Ty::USize => GroundVal::USize(k),
                            _ => return None,
                        };
                        vars.insert(*v, val);
                        i += 1;
                    }
                    Expr::Ctor(ci, args) => {
                        if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 {
                            if is_final {
                                return None;
                            }
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(ci.cidx as u64)));
                            i += 1;
                            continue;
                        }
                        if *v != ret_v {
                            return None;
                        }
                        let cidx = u8::try_from(ci.cidx).ok()?;
                        if cidx > 243 || args.len() > 255 {
                            return None;
                        }
                        let mut objs = Vec::with_capacity(args.len());
                        for a in args {
                            objs.push(ground_arg_from_ir(a, &vars)?);
                        }
                        let mut usizes = vec![0u64; ci.usize as usize];
                        let aligned_ssize = ((ci.ssize as usize) + 7) & !7;
                        let mut scalars = vec![0u8; aligned_ssize];
                        let cs_sz = 8 + 8 * (objs.len() + usizes.len()) + scalars.len();
                        if cs_sz > u16::MAX as usize {
                            return None;
                        }
                        let mut j = i + 1;
                        while j < instrs.len() {
                            match &instrs[j] {
                                Instr::Inc(_, _, true) => {
                                    j += 1;
                                }
                                Instr::USet(x, idx, y) if x == v => {
                                    let uidx = (*idx as usize).checked_sub(objs.len())?;
                                    let GroundVal::USize(val) = vars.get(y)? else {
                                        return None;
                                    };
                                    *usizes.get_mut(uidx)? = *val;
                                    j += 1;
                                }
                                Instr::SSet(x, n_objs, off, y, sty) if x == v => {
                                    let base = (*n_objs as usize)
                                        .checked_sub(objs.len() + usizes.len())?;
                                    let byte_off = base * 8 + (*off as usize);
                                    match (sty, vars.get(y)?) {
                                        (Ty::U8, GroundVal::U8(b)) => {
                                            *scalars.get_mut(byte_off)? = *b;
                                        }
                                        (Ty::U16, GroundVal::U16(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 2)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        (Ty::U32, GroundVal::U32(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 4)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        (Ty::U64, GroundVal::U64(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 8)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        _ => return None,
                                    }
                                    j += 1;
                                }
                                _ => return None,
                            }
                        }
                        return Some(GroundObj::Ctor {
                            cidx,
                            objs,
                            usizes,
                            scalars,
                            name_hash: None,
                        });
                    }
                    Expr::Box(_, y) => match vars.get(y)? {
                        GroundVal::U8(b) if !is_final => {
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(*b as u64)));
                            i += 1;
                        }
                        GroundVal::U16(w) if !is_final => {
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(*w as u64)));
                            i += 1;
                        }
                        GroundVal::U64(w) if is_final => {
                            return Some(GroundObj::Ctor {
                                cidx: 0,
                                objs: Vec::new(),
                                usizes: Vec::new(),
                                scalars: w.to_le_bytes().to_vec(),
                                name_hash: None,
                            });
                        }
                        GroundVal::USize(w) if is_final => {
                            return Some(GroundObj::Ctor {
                                cidx: 0,
                                objs: Vec::new(),
                                usizes: vec![*w],
                                scalars: Vec::new(),
                                name_hash: None,
                            });
                        }
                        _ => return None,
                    },
                    Expr::Fap(k, args) => {
                        let callee = callees.get(*k as usize)?;
                        if args.is_empty() {
                            let sym = static_ground.get(callee)?;
                            if is_final {
                                let info = ground_info
                                    .get(callee)
                                    .cloned()
                                    .unwrap_or(GroundInfo::Other);
                                return Some(GroundObj::Ref {
                                    sym: sym.clone(),
                                    info,
                                });
                            }
                            vars.insert(
                                *v,
                                GroundVal::Arg(GroundArg::Sym {
                                    decl: Some(callee.clone()),
                                    sym: sym.clone(),
                                }),
                            );
                            i += 1;
                            continue;
                        }
                        if (callee.matches_strs(&["Array", "mkEmpty"])
                            || callee.matches_strs(&["Array", "emptyWithCapacity"]))
                            && args.len() == 2
                        {
                            let GroundArg::Tagged(cap) = ground_arg_from_ir(&args[1], &vars)?
                            else {
                                return None;
                            };
                            if is_final {
                                return (cap == 0).then(|| GroundObj::Array(Vec::new()));
                            }
                            vars.insert(*v, GroundVal::Arr(Vec::new(), cap as usize));
                            i += 1;
                        } else if callee.matches_strs(&["Array", "push"]) && args.len() == 3 {
                            let Arg::Var(arr_v) = args[1] else {
                                return None;
                            };
                            let elem = ground_arg_from_ir(&args[2], &vars)?;
                            let GroundVal::Arr(prev, rem) = vars.get(&arr_v)? else {
                                return None;
                            };
                            let mut elems = prev.clone();
                            elems.push(elem);
                            let next_rem = rem.saturating_sub(1);
                            if is_final {
                                if *rem > 1 || 24 + 8 * elems.len() > u16::MAX as usize {
                                    return None;
                                }
                                return Some(GroundObj::Array(elems));
                            }
                            vars.insert(*v, GroundVal::Arr(elems, next_rem));
                            i += 1;
                        } else if callee.matches_strs(&["ByteArray", "mk"]) && is_final && args.len() == 1 {
                            let Arg::Var(arr_v) = args[0] else {
                                return None;
                            };
                            let bytes: Vec<u8> = match vars.get(&arr_v)? {
                                GroundVal::Arr(elems, 0) => {
                                    let mut out = Vec::with_capacity(elems.len());
                                    for el in elems {
                                        let GroundArg::Tagged(b) = el else {
                                            return None;
                                        };
                                        out.push(u8::try_from(*b).ok()?);
                                    }
                                    out
                                }
                                GroundVal::Arg(GroundArg::Sym {
                                    decl: Some(d), ..
                                }) => match ground_info.get(d)? {
                                    GroundInfo::ByteElems(bs) => bs.clone(),
                                    _ => return None,
                                },
                                _ => return None,
                            };
                            if 24 + bytes.len() > u16::MAX as usize {
                                return None;
                            }
                            return Some(GroundObj::ByteArray(bytes));
                        } else if callee.matches_strs(&["Lean", "Name", "str", "_override"])
                            && is_final
                            && args.len() == 2
                        {
                            let pre = ground_arg_from_ir(&args[0], &vars)?;
                            let pre_h = ground_name_hash(&pre, ground_info)?;
                            let (str_sym, s) = ground_str_arg(&args[1], &vars, ground_info)?;
                            let h = lean_rt::name::mix_hash(
                                pre_h,
                                lean_rt::name::string_hash(s.as_bytes()),
                            );
                            return Some(GroundObj::Ctor {
                                cidx: 1,
                                objs: vec![
                                    pre,
                                    GroundArg::Sym {
                                        decl: None,
                                        sym: str_sym,
                                    },
                                ],
                                usizes: Vec::new(),
                                scalars: h.to_le_bytes().to_vec(),
                                name_hash: Some(h),
                            });
                        } else if callee.matches_strs(&["Lean", "Name", "num", "_override"])
                            && is_final
                            && args.len() == 2
                        {
                            let pre = ground_arg_from_ir(&args[0], &vars)?;
                            let pre_h = ground_name_hash(&pre, ground_info)?;
                            let GroundArg::Tagged(num) = ground_arg_from_ir(&args[1], &vars)?
                            else {
                                return None;
                            };
                            let h = lean_rt::name::mix_hash(pre_h, num);
                            return Some(GroundObj::Ctor {
                                cidx: 2,
                                objs: vec![pre, GroundArg::Tagged(num)],
                                usizes: Vec::new(),
                                scalars: h.to_le_bytes().to_vec(),
                                name_hash: Some(h),
                            });
                        } else if (callee.matches_strs(&["Lean", "Name", "mkStr1"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr2"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr3"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr4"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr5"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr6"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr7"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr8"]))
                            && is_final
                            && !args.is_empty()
                        {
                            let mut h = 1723u64;
                            let mut segs = Vec::with_capacity(args.len());
                            for a in args {
                                let (str_sym, s) = ground_str_arg(a, &vars, ground_info)?;
                                h = lean_rt::name::mix_hash(
                                    h,
                                    lean_rt::name::string_hash(s.as_bytes()),
                                );
                                segs.push((str_sym, h));
                            }
                            return Some(GroundObj::NameChain(segs));
                        } else {
                            return None;
                        }
                    }
                    Expr::Pap(k, args) if is_final => {
                        let callee = callees.get(*k as usize)?;
                        let arity = world.arity(callee)?;
                        if arity <= args.len()
                            || arity > u16::MAX as usize
                            || args.len() > u16::MAX as usize
                            || 24 + 8 * args.len() > u16::MAX as usize
                        {
                            return None;
                        }
                        let mut fixed = Vec::with_capacity(args.len());
                        for a in args {
                            fixed.push(ground_arg_from_ir(a, &vars)?);
                        }
                        return Some(GroundObj::Pap {
                            callee: callee.clone(),
                            arity: arity as u16,
                            fixed,
                        });
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    None
}

fn format_ground_ctor_def(
    sym: &str,
    linkage: &str,
    cidx: u8,
    objs: &[GroundArg],
    usizes: &[u64],
    scalars: &[u8],
) -> String {
    let cs_sz = 8 + 8 * (objs.len() + usizes.len()) + scalars.len();
    let other = objs.len() as u8;
    let mut ty_parts = vec!["i32".to_owned(), "i16".to_owned(), "i8".to_owned(), "i8".to_owned()];
    let mut val_parts = vec![
        "i32 0".to_owned(),
        format!("i16 {cs_sz}"),
        format!("i8 {other}"),
        format!("i8 {cidx}"),
    ];
    if !objs.is_empty() {
        let elems: Vec<String> = objs.iter().map(GroundArg::to_ll_ptr).collect();
        ty_parts.push(format!("[{} x ptr]", objs.len()));
        val_parts.push(format!("[{} x ptr] [{}]", objs.len(), elems.join(", ")));
    }
    if !usizes.is_empty() {
        let elems: Vec<String> = usizes.iter().map(|u| format!("i64 {u}")).collect();
        ty_parts.push(format!("[{} x i64]", usizes.len()));
        val_parts.push(format!("[{} x i64] [{}]", usizes.len(), elems.join(", ")));
    }
    if !scalars.is_empty() {
        let words: Vec<String> = scalars
            .chunks_exact(8)
            .map(|c| format!("i64 {}", u64::from_le_bytes(c.try_into().unwrap())))
            .collect();
        ty_parts.push(format!("[{} x i64]", words.len()));
        val_parts.push(format!("[{} x i64] [{}]", words.len(), words.join(", ")));
    }
    format!(
        "{sym} = {linkage}unnamed_addr constant {{ {} }} {{ {} }}, align 8",
        ty_parts.join(", "),
        val_parts.join(", ")
    )
}

fn emit_ground_ir(
    fname: &ExeName,
    obj: GroundObj,
    m: &mut ModuleEmitter<'_>,
    aux_idx: &mut usize,
) -> (String, GroundInfo, Vec<String>) {
    let linkage = "internal ";
    let sym = format!("@ground.{}", fname.mangle(""));
    match obj {
        GroundObj::Ref { sym: target, info } => (target, info, Vec::new()),
        GroundObj::String(s) => {
            let bytes = s.as_bytes();
            let sz_with_nul = bytes.len() + 1;
            let char_len = s.chars().count();
            let mut with_nul = Vec::with_capacity(sz_with_nul);
            with_nul.extend_from_slice(bytes);
            with_nul.push(0);
            let def = format!(
                "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, i64, [{sz_with_nul} x i8] }} {{ i32 0, i16 0, i8 0, i8 249, i64 {sz_with_nul}, i64 {sz_with_nul}, i64 {char_len}, [{sz_with_nul} x i8] c\"{}\" }}, align 8",
                bytes_lit(&with_nul)
            );
            (sym, GroundInfo::String(s), vec![def])
        }
        GroundObj::Ctor {
            cidx,
            objs,
            usizes,
            scalars,
            name_hash,
        } => {
            let def = format_ground_ctor_def(&sym, linkage, cidx, &objs, &usizes, &scalars);
            let info = match name_hash {
                Some(h) => GroundInfo::Name(h),
                None => GroundInfo::Other,
            };
            (sym, info, vec![def])
        }
        GroundObj::NameChain(segs) => {
            let mut defs = Vec::with_capacity(segs.len());
            let mut prev = GroundArg::Tagged(0);
            let mut last_h = 1723u64;
            for (idx, (str_sym, h)) in segs.iter().enumerate() {
                last_h = *h;
                let is_last = idx + 1 == segs.len();
                let (cur_sym, cur_link) = if is_last {
                    (sym.clone(), linkage)
                } else {
                    let id = *aux_idx;
                    *aux_idx += 1;
                    (format!("@gaux.{id}"), "private ")
                };
                let objs = vec![
                    prev,
                    GroundArg::Sym {
                        decl: None,
                        sym: str_sym.clone(),
                    },
                ];
                defs.push(format_ground_ctor_def(
                    &cur_sym,
                    cur_link,
                    1,
                    &objs,
                    &[],
                    &h.to_le_bytes(),
                ));
                prev = GroundArg::Sym {
                    decl: None,
                    sym: cur_sym,
                };
            }
            (sym, GroundInfo::Name(last_h), defs)
        }
        GroundObj::Pap {
            callee,
            arity,
            fixed,
        } => {
            let csym = m.resolve_closure_sym(&callee, arity as usize);
            let cs_sz = 24 + 8 * fixed.len();
            let num_fixed = fixed.len();
            let def = if fixed.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32 }} {{ i32 0, i16 {cs_sz}, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 0, i32 0 }}, align 8"
                )
            } else {
                let elems: Vec<String> = fixed.iter().map(GroundArg::to_ll_ptr).collect();
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32, [{num_fixed} x ptr] }} {{ i32 0, i16 {cs_sz}, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 {num_fixed}, i32 0, [{num_fixed} x ptr] [{}] }}, align 8",
                    elems.join(", ")
                )
            };
            (sym, GroundInfo::Other, vec![def])
        }
        GroundObj::Array(elems) => {
            let len = elems.len();
            let cs_sz = 24 + 8 * len;
            let byte_elems: Option<Vec<u8>> = elems
                .iter()
                .map(|e| match e {
                    GroundArg::Tagged(b) => u8::try_from(*b).ok(),
                    _ => None,
                })
                .collect();
            let def = if elems.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64 }} {{ i32 0, i16 {cs_sz}, i8 0, i8 246, i64 0, i64 0 }}, align 8"
                )
            } else {
                let ptrs: Vec<String> = elems.iter().map(GroundArg::to_ll_ptr).collect();
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, [{len} x ptr] }} {{ i32 0, i16 {cs_sz}, i8 0, i8 246, i64 {len}, i64 {len}, [{len} x ptr] [{}] }}, align 8",
                    ptrs.join(", ")
                )
            };
            let info = match byte_elems {
                Some(bs) => GroundInfo::ByteElems(bs),
                None => GroundInfo::Other,
            };
            (sym, info, vec![def])
        }
        GroundObj::ByteArray(data) => {
            let len = data.len();
            let cs_sz = 24 + len;
            let def = if data.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64 }} {{ i32 0, i16 {cs_sz}, i8 1, i8 248, i64 0, i64 0 }}, align 8"
                )
            } else {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, [{len} x i8] }} {{ i32 0, i16 {cs_sz}, i8 1, i8 248, i64 {len}, i64 {len}, [{len} x i8] c\"{}\" }}, align 8",
                    bytes_lit(&data)
                )
            };
            (sym, GroundInfo::Other, vec![def])
        }
    }
}

fn exe_prelude() -> String {
    let mut s = String::from(
        r#"!0 = !{!"branch_weights", i32 1, i32 4000}
!1 = !{!"branch_weights", i32 1, i32 4}
!2 = !{!"branch_weights", i32 4000, i32 1}

declare noalias ptr @mi_malloc_small(i64) nounwind
declare noalias ptr @mi_malloc(i64) nounwind
declare void @mi_free(ptr) nounwind
declare noalias ptr @lean_alloc_small_object_core(i32) nounwind
declare i64 @lean_alloc_object(i64) nounwind
declare void @lean_free_object(ptr) nounwind
declare void @lean_inc_heartbeat() nounwind
declare void @lean_inc_ref_huge_n(ptr, i64) cold nounwind
declare void @lean_dec_ref_cold(ptr) cold nounwind
declare void @lean_mark_persistent(i64) nounwind
declare i64 @lean_cstr_to_nat(ptr) nounwind
declare i64 @lean_mk_string(ptr) nounwind
declare void @lean_internal_panic(ptr) cold noreturn nounwind
declare void @lean_internal_panic_unreachable() cold noreturn nounwind
declare void @lean_internal_panic_out_of_memory() cold noreturn nounwind
declare ptr @lean_setup_args(i32, ptr) nounwind
declare void @lean_initialize() nounwind
declare void @lean_initialize_runtime_module() nounwind
declare void @lean_io_mark_end_initialization() nounwind
declare void @lean_init_task_manager() nounwind
declare i64 @lean_run_main(ptr, i32, ptr) nounwind
declare void @lean_finalize_task_manager() nounwind
declare void @lean_io_result_show_error(i64) nounwind
declare i64 @lean_obj_once_cold(ptr, ptr, ptr) cold nounwind
declare zeroext i8 @lean_uint8_once_cold(ptr, ptr, ptr) cold nounwind
declare zeroext i16 @lean_uint16_once_cold(ptr, ptr, ptr) cold nounwind
declare i32 @lean_uint32_once_cold(ptr, ptr, ptr) cold nounwind
declare i64 @lean_uint64_once_cold(ptr, ptr, ptr) cold nounwind
declare i64 @lean_usize_once_cold(ptr, ptr, ptr) cold nounwind
declare float @lean_float32_once_cold(ptr, ptr, ptr) cold nounwind
declare double @lean_float_once_cold(ptr, ptr, ptr) cold nounwind
declare i64 @lean_apply_n(i64, i32, ptr nocapture readonly) nounwind
declare void @llvm.assume(i1) nounwind
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) nounwind
declare double @llvm.fabs.f64(double) nounwind
declare double @llvm.sqrt.f64(double) nounwind
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64) nounwind
"#,
    );
    for k in 1..=16 {
        let ps = vec!["i64"; k + 1].join(", ");
        let _ = writeln!(s, "declare i64 @lean_apply_{k}({ps}) nounwind");
    }
    // Exact Lean 4.37 `lean.h:713-747` inline RC protocol:
    // - `lean_inc(o, n)` (for compile-time `n <= LEAN_RC_INC_MAX`):
    //   ST (`rc > 0`) -> `rc += n`; unstuck MT (`(u32)rc > (u32)LEAN_RC_STICKY`) -> `atomic_fetch_sub(n, relaxed)`;
    //   persistent (`0`) or sticky -> no-op.
    // - `lean_dec(o)`:
    //   `rc > 1` -> `rc -= 1`; `rc != 0` -> `lean_dec_ref_cold(o)`; persistent (`0`) -> no-op.
    let _ = write!(
        s,
        r#"
define internal void @lean_inc_ref(i64 %o, i32 %n) alwaysinline nounwind "probe-stack"="inline-asm" {{
  %p = inttoptr i64 %o to ptr
  %rc = load i32, ptr %p, align 4
  %st = icmp sgt i32 %rc, 0
  br i1 %st, label %bump, label %not_st, !prof !2
bump:
  %rc1 = add i32 %rc, %n
  store i32 %rc1, ptr %p, align 4
  br label %done
not_st:
  %mt = icmp ugt i32 %rc, {LEAN_RC_STICKY_I32}
  br i1 %mt, label %bump_mt, label %done, !prof !0
bump_mt:
  %old = atomicrmw sub ptr %p, i32 %n monotonic, align 4
  br label %done
done:
  ret void
}}

define internal void @lean_inc(i64 %o, i32 %n) alwaysinline nounwind "probe-stack"="inline-asm" {{
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  call void @lean_inc_ref(i64 %o, i32 %n)
  br label %done
done:
  ret void
}}

define internal void @lean_dec_ref(i64 %o) alwaysinline nounwind uwtable "probe-stack"="inline-asm" {{
  %p = inttoptr i64 %o to ptr
  %rc = load i32, ptr %p, align 4
  %many = icmp sgt i32 %rc, 1
  br i1 %many, label %drop, label %cold, !prof !2
drop:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %p, align 4
  br label %done
cold:
  %nz = icmp ne i32 %rc, 0
  br i1 %nz, label %call_cold, label %done, !prof !0
call_cold:
  call void @lean_dec_ref_cold(ptr %p)
  br label %done
done:
  ret void
}}

define internal void @lean_dec(i64 %o) alwaysinline nounwind uwtable "probe-stack"="inline-asm" {{
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  call void @lean_dec_ref(i64 %o)
  br label %done
done:
  ret void
}}
"#
    );
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exe_prelude_matches_lean_4_37_rc_and_unwind_abi() {
        let ir = exe_prelude();
        // Exact Lean 4.37 sticky RC protocol: no `@lean_inc_ref_cold`, uses sticky threshold + `lean_inc_ref_huge_n`.
        assert!(!ir.contains("@lean_inc_ref_cold"));
        assert!(ir.contains("declare void @lean_inc_ref_huge_n(ptr, i64) cold nounwind"));
        assert!(ir.contains("declare void @lean_dec_ref_cold(ptr) cold nounwind\n"));
        assert!(ir.contains(&format!("icmp ugt i32 %rc, {LEAN_RC_STICKY_I32}")));
        assert!(ir.contains("atomicrmw sub ptr %p, i32 %n monotonic, align 4"));
        // Lean-generated functions and runtime helpers match stock `leanc` C mode (`nounwind uwtable` + stack probes).
        assert!(ir.contains("define internal void @lean_dec(i64 %o) alwaysinline nounwind uwtable \"probe-stack\"=\"inline-asm\""));
        for line in ir.lines().filter(|l| l.starts_with("define ")) {
            assert!(
                line.contains("\"probe-stack\"=\"inline-asm\""),
                "missing stack probe attribute on: {line}"
            );
        }
        assert!(ir.contains("declare i64 @lean_apply_1(i64, i64) nounwind\n"));
        assert!(ir.contains("declare i64 @lean_apply_16("));
        assert!(ir.contains("declare i64 @lean_apply_n(i64, i32, ptr nocapture readonly) nounwind\n"));
        // Narrow C-ABI returns carry `zeroext`.
        assert!(ir.contains("declare zeroext i8 @lean_uint8_once_cold(ptr, ptr, ptr) cold nounwind"));
        assert!(ir.contains("declare zeroext i16 @lean_uint16_once_cold(ptr, ptr, ptr) cold nounwind"));
    }

    #[test]
    fn c_abi_narrow_types_use_zeroext() {
        assert_eq!(c_abi_param_ty(&Ty::U8), "i8 zeroext");
        assert_eq!(c_abi_param_ty(&Ty::U16), "i16 zeroext");
        assert_eq!(c_abi_param_ty(&Ty::U32), "i32");
        assert_eq!(c_abi_param_ty(&Ty::U64), "i64");
        assert_eq!(c_abi_param_ty(&Ty::Float32), "float");
        assert_eq!(c_abi_param_ty(&Ty::Float), "double");
        assert_eq!(c_abi_ret_ty(&Ty::U8), "zeroext i8");
        assert_eq!(c_abi_ret_ty(&Ty::U16), "zeroext i16");
        assert_eq!(c_abi_ret_ty(&Ty::U32), "i32");
        assert_eq!(c_abi_ret_ty(&Ty::Object), "i64");
    }

    #[test]
    fn static_ground_ctor_layout_and_header() {
        let def = format_ground_ctor_def(
            "@ground.range",
            "internal ",
            0,
            &[
                GroundArg::Tagged(0),
                GroundArg::Tagged(50),
                GroundArg::Tagged(1),
            ],
            &[],
            &[],
        );
        // Header: m_rc=0, m_cs_sz=8 + 3*8 = 32, m_other=3, m_tag=0.
        assert!(def.contains("i32 0, i16 32, i8 3, i8 0"));
        assert!(def.contains("inttoptr (i64 1 to ptr)"));
        assert!(def.contains("inttoptr (i64 101 to ptr)"));
        assert!(def.contains("inttoptr (i64 3 to ptr)"));
        assert!(def.contains("align 8"));
    }

    #[test]
    fn static_ground_extracts_ctor_and_name_hash() {
        let world = ExeWorld::default();
        let mut static_ground = FxHashMap::default();
        let mut ground_info = FxHashMap::default();
        let s1 = ExeName::from_strs(&["s1"]);
        let s2 = ExeName::from_strs(&["s2"]);
        static_ground.insert(s1.clone(), "@ground.s1".to_owned());
        ground_info.insert(s1.clone(), GroundInfo::String("Lean".to_owned()));
        static_ground.insert(s2.clone(), "@ground.s2".to_owned());
        ground_info.insert(s2.clone(), GroundInfo::String("Expr".to_owned()));

        let code = Code {
            params: Vec::new(),
            nvars: 3,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(0, Ty::Object, Expr::Fap(0, vec![])),
                    Instr::VDecl(1, Ty::Object, Expr::Fap(1, vec![])),
                    Instr::VDecl(2, Ty::Object, Expr::Fap(2, vec![Arg::Var(0), Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(2))),
            },
        };
        let callees = vec![s1, s2, ExeName::from_strs(&["Lean", "Name", "mkStr2"])];
        let obj = try_extract_ground(&code, &callees, &world, &static_ground, &ground_info)
            .expect("expected Name.mkStr2 ground expr");
        let GroundObj::NameChain(segs) = obj else {
            panic!("expected NameChain");
        };
        assert_eq!(segs.len(), 2);
        let h1 = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"Lean"));
        let h2 = lean_rt::name::mix_hash(h1, lean_rt::name::string_hash(b"Expr"));
        assert_eq!(segs[0], ("@ground.s1".to_owned(), h1));
        assert_eq!(segs[1], ("@ground.s2".to_owned(), h2));
    }

    #[test]
    fn all_emitted_module_defines_carry_probe_stack() {
        let world = ExeWorld::default();
        let info = ExeModuleInfo {
            module_name: ExeName::from_strs(&["Main"]),
            pkg: None,
            is_module: true,
            uses_lean_pkg: false,
            imports: Vec::new(),
            decls: Vec::new(),
            meta_decls: FxHashSet::default(),
            inits: Vec::new(),
            exports: Vec::new(),
            closed_terms: FxHashSet::default(),
            main_info: Some((1, false)),
            fingerprint: [0u8; 32],
        };
        let ir = emit_exe_module(&info, &world);
        assert!(ir.contains("define dso_local i32 @main("));
        assert!(ir.contains("define internal i64 @run_main("));
        assert!(ir.contains("define dso_local i64 @initialize_Main("));
        assert!(ir.contains("define dso_local i64 @runtime_initialize_Main("));
        assert!(ir.contains("define dso_local i64 @meta_initialize_Main("));
        let defs: Vec<&str> = ir.lines().filter(|l| l.starts_with("define ")).collect();
        assert!(defs.len() >= 9, "expected prelude + module defines, got {}", defs.len());
        for line in defs {
            assert!(
                line.contains("\"probe-stack\"=\"inline-asm\""),
                "missing stack probe attribute on: {line}"
            );
        }
    }
}
