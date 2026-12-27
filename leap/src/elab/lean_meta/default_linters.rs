//! Lean's linters that are on by default run on every command of every project and rarely say anything. For each there
//! is a native check of the command's info trees here that tells whether it can have something to say. Where it can, or
//! where the check cannot tell, Lean's own linter runs: its messages are always Lean's.
#![forbid(unsafe_code)]
use super::lend::Lend as _;
use super::semantic_tokens::{syntax_head_info, syntax_range};
use super::syntax::is_name_path;
use super::{MetaHost, options, phm, state, syntax, terms};
use crate::core::Core;
use crate::env::{Hints, Kind};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use lean_rt::calls;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::name::{NameKey, NameMap, NameRef, NameSet};
use lean_rt::obj::*;
use lean_rt::view::{Array, Bool, IoResult, List, Opt, Prod};
use lean_rt::views::{self as lean, ExprView, InfoTreeView, InfoView, LocalDeclView, NameView, PartialContextInfoView,
    PersistentArray, PhmEntryView, PhmNode, PhmNodeView, SourceInfoView, SyntaxView};
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

type Trees = PersistentArray<lean::InfoTree>;

/// Whether `f` holds of some node's info in `trees`.
fn any_info<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>, mut f: impl FnMut(&mut Rt<H<C>>, InfoView<'_>) -> R<bool>) -> R<bool> {
    let mut work = Vec::new();
    state::pa_elems(trees, &mut work);
    let mut children = Vec::new();
    while let Some(mut t) = work.pop() {
        loop {
            match t.view() {
                InfoTreeView::Hole(_) => break,
                InfoTreeView::Context(c) => t = c.t(),
                InfoTreeView::Node(n) => {
                    if f(rt, n.i().view())? { return Ok(true); }
                    children.clear();
                    state::pa_elems(n.children(), &mut children);
                    work.extend(children.iter().copied());
                    break;
                }
            }
        }
    }
    Ok(false)
}

/// What the weak head normal form of a type that starts with a constant can start with.
#[derive(Clone, Copy)]
enum Head {
    /// Nothing that is an inductive type.
    Other,
    Inductive(Name),
    Unknown,
}

/// The head of the applications of `name`, a definition's by the heads of the bodies it unfolds to.
fn head_of<C: Core>(m: &C, mut name: Name) -> Head {
    for _ in 0..64 {
        let Some(i) = m.env().index_of(name) else { return Head::Unknown };
        let mut e = match m.env().at(m.st_ref(), i).kind {
            Kind::Induct { .. } => return Head::Inductive(name),
            Kind::Def { value, .. } => value,
            Kind::Axiom | Kind::Opaque { .. } | Kind::Ctor { .. } | Kind::Thm { .. } => return Head::Other,
            // Those that reduce.
            Kind::Rec { .. } | Kind::Quot(_) => return Head::Unknown,
        };
        let mut applied = false;
        name = loop {
            match m.st_ref().get(e) {
                E::MData(_, b) => e = b,
                E::App(f, _) => (e, applied) = (f, true),
                E::Lam(_, _, _, b) if !applied => e = b,
                E::Const(c, _) => break c,
                E::Sort(_) | E::Pi(..) => return Head::Other,
                _ => return Head::Unknown,
            }
        };
    }
    Head::Unknown
}

/// Whether the inductive type `name` has a constructor without fields whose name ends in `last`.
fn has_constant_named<C: Core>(m: &C, name: Name, last: &str) -> bool {
    let at = |n: Name| m.env().index_of(n).map(|i| &m.env().at(m.st_ref(), i).kind);
    let Some(Kind::Induct { ctors, .. }) = at(name) else { return true };
    ctors.iter().any(|&c| m.st_ref().names.last_str(c) == Some(last)
        && !matches!(at(c), Some(Kind::Ctor { nfields: 1.., .. })))
}

/// Whether a variable `last` of type `ty`, in the local context `lctx`, can be one that `constructorNameAsVariable`
/// reports: its type is an inductive one with a constructor of that name and no fields.
fn names_constructor<C: Core>(
    rt: &mut Rt<H<C>>, lctx: Ref<'_, lean::LocalContext>, mut ty: Ref<'_, lean::Expr>, last: &str, heads: &mut FxHashMap<Name, Head>,
) -> R<bool> {
    let mut applied = false;
    loop {
        ty = match ty.view(rt)? {
            ExprView::Mdata(d) => d.expr(rt)?,
            ExprView::App(a) => { applied = true; a.fn_(rt)? }
            ExprView::Sort(_) | ExprView::ForallE(_) | ExprView::Lit(_) => return Ok(false),
            ExprView::Lam(_) if !applied => return Ok(false),
            ExprView::Fvar(x) => {
                let x = x.fvar_id(rt)?;
                return Ok(!matches!(phm::id_value(lctx.fvar_id_to_decl(), x).map(|d| d.view()), Some(LocalDeclView::Cdecl(_))));
            }
            ExprView::Const(c) => {
                let name = c.decl_name(rt)?.to_owned();
                let name = syntax::native_name_ref(&mut rt.host, name.borrow());
                let m = &rt.elab().m;
                return Ok(match *heads.entry(name).or_insert_with(|| head_of(m, name)) {
                    Head::Other => false,
                    Head::Inductive(t) => has_constant_named(m, t, last),
                    Head::Unknown => true,
                });
            }
            _ => return Ok(true),
        };
    }
}

/// The value of a custom info of the type `path`, in its representation `T`.
fn custom<'a, T: lean_rt::verified::Shape>(i: Ref<'a, lean::CustomInfo>, path: &[&[u8]]) -> R<Option<Ref<'a, T>>> {
    let value: Ref<'a, Prod<lean::Name, Any>> = i.value().downcast().map_err(Trap)?;
    if !is_name_path(value.fst(), path) { return Ok(None); }
    value.snd().downcast().map(Some).map_err(Trap)
}

const BODY_INFO: &[&[u8]] = &[b"Lean", b"Elab", b"Term", b"BodyInfo"];
const COE_TRACE: &[&[u8]] = &[b"Lean", b"Elab", b"Term", b"CoeExpansionTrace"];
const UNUSED_SIMP_ARGS: &[&[u8]] = &[b"Lean", b"Elab", b"Tactic", b"UnusedSimpArgsInfo"];

/// `Lean.Linter.constructorNameAsVariable`: bound variables that are named like a constructor of their type.
fn constructor_names<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>) -> R<bool> {
    let mut heads = FxHashMap::default();
    any_info(rt, trees, |rt, i| {
        let InfoView::OfTermInfo(i) = i else { return Ok(false) };
        let i = i.i();
        if !i.is_binder() { return Ok(false); }
        let SyntaxView::Ident(id) = i.to_elab_info().stx().view() else { return Ok(false) };
        let NameView::Str(name) = id.val().view() else { return Ok(false) };
        if !matches!(name.pre().view(), NameView::Anonymous) { return Ok(false); }
        let ExprView::Fvar(x) = i.expr().view(rt)? else { return Ok(false) };
        let x = x.fvar_id(rt)?;
        let Some(decl) = phm::id_value(i.lctx().fvar_id_to_decl(), x) else { return Ok(false) };
        let ty = i.expected_type().get().unwrap_or_else(|| match decl.view() {
            LocalDeclView::Cdecl(d) => d.type_(),
            LocalDeclView::Ldecl(d) => d.type_(),
        });
        names_constructor(rt, i.lctx(), ty, name.str().as_str(), &mut heads)
    })
}

/// `Lean.Linter.Coe.coeLinter`: coercions that are deprecated, and those core does not use.
fn coercions<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_, Any>, trees: Ref<'_, Trees>) -> R<bool> {
    let mut fine = NameSet::default();
    any_info(rt, trees, |rt, i| {
        let InfoView::OfCustomInfo(i) = i else { return Ok(false) };
        let Some(coes) = custom::<List<lean::Name>>(i.i(), COE_TRACE)? else { return Ok(false) };
        for c in coes.iter() {
            if fine.contains(&NameRef(c)) { continue; }
            if is_name_path(c, &[b"optionCoe"]) || is_name_path(c, &[b"instCoeSubarrayArray"])
                || calls::library_deprecated(rt, env.to_owned(), c.to_owned())? { return Ok(true); }
            fine.insert(NameKey::of(c));
        }
        Ok(false)
    })
}

/// `Lean.Linter.unusedSimpArgs`: arguments that no run of a `simp` call used, and runs of one call that differ in the
/// number of its arguments, which is an error.
fn unused_simp_args<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>) -> R<bool> {
    let mut sizes = FxHashMap::default();
    any_info(rt, trees, |_, i| {
        let InfoView::OfCustomInfo(i) = i else { return Ok(false) };
        let Some(mask) = custom::<Array<Bool>>(i.i(), UNUSED_SIMP_ARGS)? else { return Ok(false) };
        let mut size = 0;
        for used in mask.iter() {
            if !used.get() { return Ok(true); }
            size += 1;
        }
        Ok(syntax_range(i.i().stx(), true).is_some_and(|at| *sizes.entry(at).or_insert(size) != size))
    })
}

/// The declarations of one tree: those it makes (`Lean.Linter.getNewDecls`) and those whose bodies it has
/// (`Lean.Linter.getDeclsByBody`).
#[derive(Default)]
struct Declared { new: Vec<Name>, by_body: Vec<Name> }

fn declared<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>) -> R<Vec<Declared>> {
    let mut roots = Vec::new();
    state::pa_elems(trees, &mut roots);
    let mut out = Vec::with_capacity(roots.len());
    let mut children = Vec::new();
    for root in roots {
        let mut found = Declared::default();
        let mut work = vec![(root, None::<Ref<'_, lean::Name>>)];
        while let Some((mut t, mut parent)) = work.pop() {
            loop {
                match t.view() {
                    InfoTreeView::Hole(_) => break,
                    InfoTreeView::Context(c) => {
                        if let PartialContextInfoView::ParentDeclCtx(p) = c.i().view() { parent = Some(p.parent_decl()); }
                        t = c.t();
                    }
                    InfoTreeView::Node(n) => {
                        match n.i().view() {
                            InfoView::OfCustomInfo(i) => if let Some(p) = parent && custom::<Opt<lean::Expr>>(i.i(), BODY_INFO)?.is_some() {
                                found.by_body.push(syntax::native_name_ref(&mut rt.host, p));
                            },
                            InfoView::OfTermInfo(i) if i.i().is_binder() => if let ExprView::Const(c) = i.i().expr().view(rt)? {
                                let c = c.decl_name(rt)?;
                                found.new.push(syntax::native_name_ref(&mut rt.host, c));
                            },
                            _ => {}
                        }
                        children.clear();
                        state::pa_elems(n.children(), &mut children);
                        work.extend(children.iter().rev().map(|&c| (c, parent)));
                        break;
                    }
                }
            }
        }
        out.push(found);
    }
    Ok(out)
}

/// `Lean.Linter.DefProp.defPropLinter`: definitions that are propositions.
fn propositions<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>) -> R<bool> {
    for t in declared(rt, trees)? {
        for name in t.by_body {
            let m = &mut rt.elab().m;
            let Some(i) = m.env().index_of(name) else { return Ok(true) };
            let c = m.env().at(m.st_ref(), i);
            let Kind::Def { hints, .. } = &c.kind else { continue };
            if matches!(hints, Hints::Abbrev) { continue; }
            let ty = c.ty;
            if !matches!(m.is_prop(ty), Ok(false)) { return Ok(true); }
        }
    }
    Ok(false)
}

/// The parameters in `l`, as a set of places in `params`. `known` holds the levels seen so far.
fn level_params<C: Core>(m: &C, l: Level, params: &[Name], known: &mut FxHashMap<Level, u64>) -> u64 {
    if let Some(&set) = known.get(&l) { return set; }
    let set = match m.st_ref().lv.get(l) {
        LNode::Zero | LNode::MVar(_) => 0,
        LNode::Succ(a) => level_params(m, a, params, known),
        LNode::Max(a, b) | LNode::IMax(a, b) => level_params(m, a, params, known) | level_params(m, b, params, known),
        LNode::Param(n) => params.iter().position(|&p| p == n).map_or(0, |i| 1 << i),
    };
    known.insert(l, set);
    set
}

/// `CheckUnivs.univParamsGrouped`: the sets of parameters of the levels in `e`, but for the arguments of `own` constants.
fn grouped_params<C: Core>(m: &C, e: Expr, params: &[Name], own: &[Name], sets: &mut FxHashSet<u64>) {
    let (mut seen, mut known) = (FxHashSet::default(), FxHashMap::default());
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        if !seen.insert(e) { continue; }
        match m.st_ref().get(e) {
            E::Sort(l) => { sets.insert(level_params(m, l, params, &mut known)); }
            E::Const(n, us) => {
                let names = &m.st_ref().names;
                let proof = || names.last_str(n).is_some_and(|s| s.starts_with("proof_")) && own.contains(&names.prefix(n));
                if own.contains(&n) || proof() { continue; }
                for &l in m.st_ref().lv.list_get(us) { sets.insert(level_params(m, l, params, &mut known)); }
            }
            E::App(f, a) => work.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => work.extend([t, b]),
            E::Let(_, t, v, b, _) => work.extend([t, v, b]),
            E::Proj(_, _, b) | E::MData(_, b) => work.push(b),
            _ => {}
        }
    }
}

/// `Lean.Linter.CheckUnivs.checkUnivsLinter`: universe parameters that only occur together.
fn joint_universes<C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'_, Trees>) -> R<bool> {
    for t in declared(rt, trees)? {
        let m = &rt.elab().m;
        let get = |n: Name| m.env().index_of(n).map(|i| m.env().at(m.st_ref(), i));
        for (k, &name) in t.new.iter().enumerate() {
            if t.new[..k].contains(&name) { continue; }
            let Some(c) = get(name) else { return Ok(true) };
            // A single parameter occurs alone wherever it occurs.
            if c.lparams.len() < 2 { continue; }
            if c.lparams.len() > 64 { return Ok(true); }
            let mut own = t.new.clone();
            let mut sets = FxHashSet::default();
            if let Kind::Induct { all, ctors, .. } = &c.kind {
                own.extend(all);
                for &ctor in ctors {
                    let Some(ctor) = get(ctor) else { return Ok(true) };
                    grouped_params(m, ctor.ty, &c.lparams, &own, &mut sets);
                }
            }
            grouped_params(m, c.ty, &c.lparams, &own, &mut sets);
            // `CheckUnivs.badParams`: one that occurs alone, or alone but for such ones, is fine.
            let mut fine = 0u64;
            loop {
                let alone = sets.iter().map(|s| s & !fine).filter(|s| s.is_power_of_two()).fold(0, |a, s| a | s);
                if alone == 0 { break; }
                fine |= alone;
            }
            if sets.iter().any(|s| s & !fine != 0) { return Ok(true); }
        }
    }
    Ok(false)
}

/// What `UnusedVariables.collectReferences` collects: the variables bound at each range, those used, those that stand
/// for others, and where the terms are that use more. Lean leaves out variables where the linter is off, so those bound
/// at one range under other options (by their address) are apart.
#[derive(Default)]
struct References<'a> {
    constants: FxHashSet<(u32, u32)>,
    bound: FxHashMap<((u32, u32), usize), Vec<Ref<'a, lean::FVarId>>>,
    used: NameSet,
    aliases: NameMap<Ref<'a, lean::FVarId>>,
    assignments: Vec<Ref<'a, PhmNode<lean::MVarId, lean::Expr>>>,
    bodies: Vec<Ref<'a, lean::Expr>>,
}

impl<'a> References<'a> {
    fn original(&self, mut x: Ref<'a, lean::FVarId>) -> Ref<'a, lean::FVarId> {
        while let Some(&y) = self.aliases.get(&NameRef(x)) { x = y; }
        x
    }
    /// Whether no range binds only variables that are not used under some options, but where a constant is declared.
    fn all_used(&self) -> bool {
        self.bound.iter().all(|((at, _), xs)| self.constants.contains(at) || xs.iter().any(|&x| self.used.contains(&NameRef(self.original(x)))))
    }
}

/// The range of an info's syntax (`Lean.Elab.Info.range?`) whose head the user wrote.
fn written(stx: Ref<'_, lean::Syntax>) -> Option<(u32, u32)> {
    let range = syntax_range(stx, true)?;
    matches!(syntax_head_info(stx)?.view(), SourceInfoView::Original(_)).then_some(range)
}

fn has_tactic(t: Ref<'_, lean::InfoTree>) -> bool {
    let (mut work, mut children) = (vec![t], Vec::new());
    while let Some(t) = work.pop() {
        match t.view() {
            InfoTreeView::Hole(_) => {}
            InfoTreeView::Context(c) => work.push(c.t()),
            InfoTreeView::Node(n) => {
                if matches!(n.i().view(), InfoView::OfTacticInfo(_)) { return true; }
                children.clear();
                state::pa_elems(n.children(), &mut children);
                work.extend(children.iter().copied());
            }
        }
    }
    false
}

/// `UnusedVariables.collectReferences`. None where Lean's own has to decide.
fn references<'a, C: Core>(rt: &mut Rt<H<C>>, trees: Ref<'a, Trees>, command: (u32, u32)) -> R<Option<References<'a>>> {
    let analyze = Obj::<lean::Name>::of_str("linter.unusedVariables.analyzeTactics");
    let mut r = References::default();
    let mut children = Vec::new();
    state::pa_elems(trees, &mut children);
    // Each tree with whether it is in a body that tactics made, and the options there.
    let mut work: Vec<_> = children.iter().rev().map(|&t| (t, false, 0)).collect();
    while let Some((mut t, mut ignored, mut scope)) = work.pop() {
        let n = loop {
            match t.view() {
                InfoTreeView::Hole(_) => break None,
                InfoTreeView::Context(c) => {
                    if let PartialContextInfoView::CommandCtx(c) = c.i().view() {
                        let here = c.info().options();
                        if options::bool_in(here, analyze.borrow(), false) { return Ok(None); }
                        scope = here.addr();
                    }
                    t = c.t();
                }
                InfoTreeView::Node(n) => break Some(n),
            }
        };
        let Some(n) = n else { continue };
        children.clear();
        state::pa_elems(n.children(), &mut children);
        match n.i().view() {
            InfoView::OfCustomInfo(i) => if let Some(body) = custom::<Opt<lean::Expr>>(i.i(), BODY_INFO)? && let Some(value) = body.get() {
                if terms::has_mvar(rt, value)? { return Ok(None); }
                r.bodies.push(value);
                ignored |= children.iter().any(|&c| has_tactic(c));
            },
            _ if ignored => {}
            InfoView::OfTermInfo(i) => {
                let i = i.i();
                let stx = i.to_elab_info().stx();
                match i.expr().view(rt)? {
                    ExprView::Const(_) if i.is_binder() => r.constants.extend(written(stx)),
                    ExprView::Fvar(x) => {
                        let x = x.fvar_id(rt)?;
                        if let Some(range) = written(stx) {
                            if !i.is_binder() {
                                r.used.insert(NameKey::of(x));
                            } else if command.0 <= range.0 && range.0 < command.1
                                && let Some(d) = phm::id_value(i.lctx().fvar_id_to_decl(), x)
                                && !terms::constructors::has_macro_scopes(match d.view() { LocalDeclView::Cdecl(d) => d.user_name(), LocalDeclView::Ldecl(d) => d.user_name() })
                                && !starts_with_underscore(stx) {
                                r.bound.entry((range, scope)).or_default().push(x);
                            }
                        }
                    }
                    _ => {}
                }
            }
            InfoView::OfTacticInfo(i) => r.assignments.push(i.i().mctx_after().e_assignment()),
            InfoView::OfFVarAliasInfo(i) => {
                let (id, base) = (i.i().id_(), r.original(i.i().base_id()));
                // The aliases have no cycles.
                if NameRef(id) == NameRef(base) { return Ok(None); }
                r.aliases.insert(NameKey::of(id), base);
            }
            _ => {}
        }
        work.extend(children.iter().rev().map(|&c| (c, ignored, scope)));
    }
    Ok(Some(r))
}

/// Whether a binder's identifier, or that of its `declId`, starts with `_`.
fn starts_with_underscore(stx: Ref<'_, lean::Syntax>) -> bool {
    let id = match stx.view() {
        SyntaxView::Node(n) if is_name_path(n.kind(), &[b"Lean", b"Parser", b"Command", b"declId"]) => n.args().get(0).unwrap_or(stx),
        _ => stx,
    };
    matches!(id.view(), SyntaxView::Ident(i) if matches!(i.val().view(), NameView::Str(s) if s.str().as_str().starts_with('_')))
}

/// `UnusedVariables.visitAssignments`: the variables in the terms, each shared part once.
fn used_in_terms<C: Core>(rt: &mut Rt<H<C>>, r: &mut References<'_>) -> R<()> {
    let mut seen = FxHashSet::default();
    let mut nodes = std::mem::take(&mut r.assignments);
    let mut terms_ = std::mem::take(&mut r.bodies);
    while let Some(n) = nodes.pop() {
        if !seen.insert(n.addr()) { continue; }
        match n.view() {
            PhmNodeView::Entries(e) => for e in e.es().iter() {
                match e.view() {
                    PhmEntryView::Entry(x) => terms_.push(x.val()),
                    PhmEntryView::Ref(n) => nodes.push(n.node()),
                    PhmEntryView::Null => {}
                }
            },
            PhmNodeView::Collision(c) => terms_.extend(c.vs().iter()),
        }
    }
    while let Some(e) = terms_.pop() {
        if !terms::has_fvar(rt, e)? || !seen.insert(e.addr()) { continue; }
        match e.view(rt)? {
            ExprView::Fvar(x) => { let x = x.fvar_id(rt)?; r.used.insert(NameKey::of(x)); }
            ExprView::App(a) => { terms_.push(a.fn_(rt)?); terms_.push(a.arg(rt)?); }
            ExprView::Lam(b) => { terms_.push(b.binder_type(rt)?); terms_.push(b.body(rt)?); }
            ExprView::ForallE(b) => { terms_.push(b.binder_type(rt)?); terms_.push(b.body(rt)?); }
            ExprView::LetE(l) => { terms_.push(l.type_(rt)?); terms_.push(l.value(rt)?); terms_.push(l.body(rt)?); }
            ExprView::Mdata(d) => terms_.push(d.expr(rt)?),
            ExprView::Proj(p) => terms_.push(p.struct_(rt)?),
            _ => {}
        }
    }
    Ok(())
}

/// `Lean.Linter.UnusedVariables.unusedVariables`: bound variables that nothing uses. Which of them are fine all the
/// same is for the linter's own ignore functions.
fn unused_variables<C: Core>(rt: &mut Rt<H<C>>, command: Ref<'_, lean::Syntax>, trees: Ref<'_, Trees>) -> R<bool> {
    let Some(range) = syntax_range(command, false) else { return Ok(false) };
    let Some(mut r) = references(rt, trees, range)? else { return Ok(true) };
    // What stands for a used variable counts as used, first of those used directly and then of all.
    let resolve = |r: &mut References<'_>| {
        let more: Vec<_> = r.aliases.keys().filter(|x| r.used.contains(*x)).map(|x| r.aliases[x]).collect();
        for x in more { let x = r.original(x); r.used.insert(NameKey::of(x)); }
    };
    resolve(&mut r);
    if r.all_used() { return Ok(false); }
    used_in_terms(rt, &mut r)?;
    resolve(&mut r);
    Ok(!r.all_used())
}

/// Lean's linter `$name`, which runs only where `$check` finds that it can report something.
macro_rules! linter {
    ($f:ident, $sig:ident, |$rt:ident, [$($captured:ident)?] $stx:ident; $command:ident| $check:expr) => {
        lean_rt::prim! {
            fn $f[C: Core]($rt: H<C>) for lean_rt::overrides::$sig => ($($captured,)? $stx, ctx, state, world) -> Obj<IoResult<Any>> {
                let held = state.read_ref_cell(false).downcast::<lean::CommandState>().map_err(Trap)?;
                let $command = held.borrow();
                let reports = $check?;
                drop(held);
                if reports { return $rt.fallback_fn(($($captured,)? $stx, ctx, state, world)); }
                Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
            }
        }
    };
}
linter!(constructor_name_as_variable, ConstructorNameAsVariable, |rt, [] stx; command| constructor_names(rt, command.info_state().trees()));
linter!(coe_linter, CoeLinter, |rt, [] stx; command| coercions(rt, command.env(), command.info_state().trees()));
linter!(unused_simp_args_linter, UnusedSimpArgs, |rt, [] stx; command| unused_simp_args(rt, command.info_state().trees()));
linter!(def_prop, DefPropLinter, |rt, [] stx; command| propositions(rt, command.info_state().trees()));
linter!(check_univs, CheckUnivsLinter, |rt, [] stx; command| joint_universes(rt, command.info_state().trees()));
linter!(unused_variables_linter, UnusedVariables, |rt, [ignore] stx; command| unused_variables(rt, stx.borrow(), command.info_state().trees()));

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(constructor_name_as_variable::<C>());
    rt.over_sig(coe_linter::<C>());
    rt.over_sig(unused_simp_args_linter::<C>());
    rt.over_sig(def_prop::<C>());
    rt.over_sig(check_univs::<C>());
    rt.over_sig(unused_variables_linter::<C>());
}
