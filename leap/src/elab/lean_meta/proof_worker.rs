//! An asynchronous theorem body reads the command version at its signature.
//! Only the result and work local to this proof travel back to the owner.
#![forbid(unsafe_code)]
use super::lend::Lend;
use super::{Elab, Meta, PendingCommandLint, command_runtime, proof_child, env, info, options, lint_worker::LogRoots};
use crate::core::Core;
use crate::branch_terms::{BranchDeclaration, BranchDeclarations, BranchRealizations, BranchSyntax, BranchTerms, TermRoots};
use crate::env::Block;
use crate::modules::Exported;
use crate::record::Record;
use crate::elab::{command_state::CommandState, decl::ProofBody, hygiene};
use crate::env::{Const, Proof};
use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::sync::Arc;
type Runtime = lean_rt::interp::Rt<super::MetaHost<Native>>;
use crate::meta::Meta as Native;
use crate::name::Name;
use lean_rt::containers::SendObjs;
use lean_rt::interp::Trap;
use lean_rt::obj::Obj;
use lean_rt::typed::Erased;
use lean_rt::view::Nat;

pub(in crate::elab) use proof_child::{Side, fork};

type Result<T> = std::result::Result<T, String>;

struct Frame {
    command: CommandState,
    opts: crate::meta::Opts,
    position: u32,
    scope: u64,
    quotation: hygiene::SavedQuotScope,
    reference: crate::syntax::Syntax,
    suppress: bool,
    parser: Option<crate::elab::syntax_cmds::elab_host::ParserView>,
    messages: LogRoots,
    frozen: usize,
    info_epoch: usize,
}

pub(in crate::elab) struct Input {
    roots: Vec<env::State>,
    frame: Frame,
    tasks_before: usize,
}

pub(crate) struct Pending {
    pub(crate) index: usize,
    pub(crate) header_records: usize,
    pub(crate) header_revision: usize,
    pub(in crate::elab) name: Name,
    pub(in crate::elab) goals_accomplished: Option<crate::syntax::Syntax>,
    owner: Rc<Owner>,
    tasks_before: usize,
    installed: Option<Box<Report>>,
}

/// The native declarations must be installed before a declaration
/// attribute can query the kernel. The task log and trees still belong
/// to the enclosing command, reported at its position in the file.
struct Report {
    finished: Finished,
    tasks: Option<super::LeanSnapshotTasks>,
    trees: Vec<Obj<lean_rt::views::InfoTree>>,
    goals_accomplished: bool,
}

pub(crate) struct Published {
    pub(crate) constants: Vec<Const>,
    pub(crate) records: Vec<Record>,
    /// A declaration seen by the owner can still be awaiting submission
    /// in an attribute or a later command. Its first use owns the check.
    pub(crate) reused: Vec<Reused>,
    /// Computed after the attributes, like the enclosing command's
    /// no_index records. They are emitted at the end of the command.
    pub(crate) no_index: Vec<Record>,
}

pub(crate) struct Reused {
    pub(crate) position: usize,
    /// An adopted constant already has a check, so the two positions
    /// in an outstanding command need not advance together.
    pub(crate) check_at: usize,
    pub(crate) name: Name,
}

pub(crate) struct Finished {
    pub(crate) published: Published,
    /// Where the command's messages come from, when a child finishes it.
    pub(crate) log: Option<ChildLog>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Check {
    marker_id: Option<u64>,
    seq: u64,
    msg_pos: usize,
    #[serde(skip)]
    inherited: Option<usize>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Output {
    value: Option<BranchTerms>,
    goals_accomplished: bool,
    #[serde(skip)]
    trees: Vec<usize>,
    #[serde(skip)]
    messages: LogRoots,
    effects: Effects,
    /// The proof's seconds in a child.
    seconds: f64,
    /// The cells of the module that it read in a child.
    seen: Vec<usize>,
}

/// Only declarations made in the proof. Names and terms in the published
/// prefix keep their original indices. Private indices are packet-local.
#[derive(serde::Serialize, serde::Deserialize)]
struct Auxiliary {
    limit: Option<crate::kernel::worker::CheckLimit>,
    reference: Option<BranchSyntax>,
    suppressed: bool,
    realized: bool,
    #[serde(skip)]
    refusal: Option<Box<crate::elab::command::Refusal<CheckedAxiom, usize>>>,
}

/// Lean's addAsAxiom can preserve the original type or use a closed
/// sorry type with no universe parameters. Keep the actual checked form.
struct CheckedAxiom {
    levels: std::ops::Range<usize>,
    ty: usize,
}

impl CheckedAxiom {
    fn capture(c: Const, terms: &mut TermRoots) -> Self {
        debug_assert!(matches!(c.kind, crate::env::Kind::Axiom) && !c.unsafe_);
        let start = terms.names.len();
        terms.names.extend(c.lparams);
        let ty = terms.exprs.len();
        terms.exprs.push(c.ty);
        Self { levels: start..terms.names.len(), ty }
    }

    fn read(&self, name: Name, terms: &TermRoots) -> Const {
        Const {
            name, lparams: terms.names[self.levels.clone()].to_vec(), ty: terms.exprs[self.ty],
            kind: crate::env::Kind::Axiom, unsafe_: false,
        }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Realized {
    packet: Arc<BranchRealizations>,
    memos: Vec<Memo>,
    owners: Vec<(usize, usize)>,
    /// Each name, whether it is of the branch only, and what `private_realizations` has for it.
    names: Vec<(usize, bool, Option<Option<usize>>)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Memo {
    key: usize,
    constants: Vec<usize>,
    #[serde(with = "crate::branch_terms::packet_json")]
    records: Vec<(bool, serde_json::Value)>,
    #[serde(skip)]
    task: Option<usize>,
}

impl Realized {
    fn capture(e: &Elab<Native>, terms: &mut TermRoots, roots: &mut env::reader::Roots) -> Result<Self> {
        use crate::elab::RealizationRecord;
        let mut name = |n: Name| {
            let at = terms.names.len();
            terms.names.push(n);
            at
        };
        let mut memos = Vec::new();
        let mut owners = Vec::new();
        let mut names = Vec::new();
        let mut exports = Vec::new();
        for n in &e.unlinted_realizations {
            // A backtracked attempt may still have a memo. It did not
            // contribute a declaration to this branch.
            if e.command.dropped_realized.contains(n)
                || (e.command.held_realizations.contains_key(n) && !e.branch_realized.contains(n))
            {
                continue;
            }
            let private = e.command.private_realizations.get(n).map(|owner| owner.map(&mut name));
            names.push((name(*n), e.command.branch_only_realized.contains(n), private));
            if let Some(owner) = e.realization_owner(*n, e.m.env.index_of(*n)) {
                owners.push((name(*n), name(owner.name)));
            }
            if let Some(r) = e.command.realized_by.get(n) {
                let records = r.records.iter().map(|record| {
                    let (installed, record) = match record {
                        RealizationRecord::Installed(record) => (true, record),
                        RealizationRecord::Pending(record) => (false, record),
                    };
                    (installed, record.to_json(&e.m.st.names))
                }).collect();
                let task = e.command.realized_by.snapshot(n).map(|t| roots.add(t.borrow()));
                memos.push(Memo { key: name(*n), constants: r.consts.iter().map(|n| name(*n)).collect(), records, task });
            }
        }
        let constants = if e.effects.consts.is_empty() { Vec::new() } else {
            let modules = e.m.modules.as_ref().ok_or("proof outside a module")?;
            let module = modules.current.ok_or("proof has no module")?;
            for c in &e.effects.consts {
                let i = e.m.env.index_of(c.name).ok_or("missing proof declaration")?;
                exports.push(modules.exported_form(module, i).ok_or("missing proof export")?);
            }
            let declarations = e.effects.consts.iter().collect::<Vec<_>>();
            crate::build::const_section::write_in(&e.m.st, &declarations, &e.m.env, Some(module))
        };
        let packet = Arc::new(BranchRealizations { constants, exports });
        Ok(Self { packet, memos, owners, names })
    }

    fn declarations(&self, e: &mut Elab<Native>) -> Result<Vec<Const>> {
        if self.packet.constants.is_empty() { return Ok(Vec::new()); }
        let current = e.m.modules.as_ref().and_then(|ms| ms.current).ok_or("no current module")?;
        let (decls, wf, structural) = crate::build::const_section::read_all(
            &mut e.m.st, current, &self.packet.constants, &Default::default(), false,
        );
        if !wf.is_empty() || !structural.is_empty() { return Err("recursive realization in proof".into()); }
        Ok(decls)
    }

    fn install_constants(&self, e: &mut Elab<Native>) -> Result<Published> {
        let mut reused = Vec::new();
        let mut replayed = Vec::new();
        let mut made = Vec::with_capacity(self.packet.exports.len());
        if !self.packet.constants.is_empty() {
            let current = e.m.modules.as_ref().and_then(|ms| ms.current).ok_or("no current module")?;
            let decls = self.declarations(e)?;
            for (c, export) in decls.into_iter().zip(self.packet.exports.iter().copied()) {
                // A main-branch attribute can realize a name first
                // projected from this proof. Its public view takes
                // precedence over the complete realization.
                let on_main = e.command.main_projections.contains(&c.name);
                let export = if on_main && e.module_file && !e.m.st.names.is_private(c.name)
                    && matches!(c.kind, crate::env::Kind::Thm { .. }) { Exported::Axiom } else { export };
                // An adoption makes the current module a holder, not
                // the originating module. Both are one installation.
                let held = !e.m.branch_hides(c.name) && e.m.env.index_of(c.name)
                    .and_then(|i| e.m.modules.as_ref()?.exported_form(current, i)).is_some();
                // A discarded command can leave a memo and an installation
                // without a module entry. A proof that restores it owns the
                // entry at this position, just as on the command branch.
                if held && let Some(previous) = e.command.held_realizations.get(&c.name)
                    && previous.consts.iter().any(|d| d.name == c.name)
                {
                    replayed.push(c.name);
                    made.push(e.adopt_realized_const(&c, export).map_err(|ex| e.failure_text(ex))?);
                    e.m.queue_check(c.name);
                    continue;
                }
                // One that only an import has is adopted below.
                if held {
                    let other = e.m.env.get(&e.m.st, c.name).ok_or("missing installed proof realization")?;
                    let ty = e.m.current_adopted_exact_ty(c.name).unwrap_or(other.ty);
                    if !crate::meta::alpha_eq(&e.m.st, c.ty, ty, &mut Default::default()) {
                        return Err(format!("conflicting proof realization {}", e.m.st.names.display(c.name)));
                    }
                    reused.push(Reused { position: made.len(), check_at: e.m.kernel_pending.len(), name: c.name });
                    continue;
                }
                e.publish_realized_const(c, export).map_err(|ex| e.failure_text(ex))?;
                made.push(e.effects.consts.pop().expect("published realization"));
            }
        }
        if !replayed.is_empty() {
            // compileDecls checks membership in the Lean constants map.
            // A discarded request's binding belongs to an earlier branch.
            let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
            env::bind_replayed(&mut layer.rt, &replayed);
        }
        Ok(Published { constants: made, reused, no_index: Vec::new(), records: Vec::new() })
    }

    /// `installed`: the realizations that the module didn't have before this proof.
    fn install(self, e: &mut Elab<Native>, mut lint: Option<&mut PendingCommandLint>, terms: &TermRoots, values: &[Obj],
        installed: &rustc_hash::FxHashSet<Name>) -> Result<()> {
        use crate::elab::{Realization, RealizationRecord};
        for (i, branch, private) in self.names {
            let n = terms.names[i];
            if let Some(lint) = &mut lint {
                lint.frame.linter_realized.insert(n);
            } else {
                e.unlinted_realizations.insert(n);
            }
            for command in std::iter::once(&mut e.command).chain(lint.as_deref_mut().map(|l| &mut l.command)) {
                // A memo survives backtracking independently of branch
                // membership. Replaying a dropped installation in a proof
                // makes it visible on that proof's branch alone. So does
                // making one again that an `example` discarded.
                let dropped = command.dropped_realized.remove(&n).is_some();
                let held = command.held_realizations.remove(&n).is_some();
                let on_main = command.main_projections.remove(&n).is_some() || (!dropped && !held
                    && !command.async_realized.contains(&n) && !installed.contains(&n)
                    && (command.realized_by.contains_key(&n) || command.realized_consts.contains(&n)));
                if on_main { continue; }
                command.async_realized.insert(n);
                if branch { command.branch_only_realized.insert(n); }
                if let Some(owner) = private { command.private_realizations.insert(n, owner.map(|i| terms.names[i])); }
            }
        }
        for memo in self.memos {
            let key = terms.names[memo.key];
            let records = memo.records.into_iter().map(|(installed, value)| {
                let record = Record::from_value(&mut e.m.st.names, &value)?;
                Ok(if installed { RealizationRecord::Installed(record) } else { RealizationRecord::Pending(record) })
            }).collect::<Result<Vec<_>>>()?;
            let realization = Realization {
                consts: memo.constants.into_iter().map(|i| terms.names[i]).collect(), records: records.into(),
            };
            for command in std::iter::once(&mut e.command).chain(lint.as_deref_mut().map(|l| &mut l.command)) {
                if command.realized_by.contains_key(&key) { continue; }
                command.realized_consts.extend(realization.consts.iter().copied());
                command.realized_by.insert(key, realization.clone(), memo.task.map(|i| values[i].clone()));
            }
        }
        for (n, owner) in self.owners {
            e.note_realization_owner(terms.names[n], terms.names[owner]);
        }
        Ok(())
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Compilation {
    groups: Vec<(std::ops::Range<usize>, crate::elab::CompileErrors, BranchSyntax, Option<usize>, Option<crate::elab::CompileGenerator<usize>>)>,
    inlines: Vec<(usize, u8, bool)>,
    implementations: Vec<(usize, usize)>,
}

/// Taking up what a proof made is work that the module has only when the proof ran in a child or on demand. Its Lean runs
/// take no number of the elaboration's, which show in the names of variables that extensions store.
fn numbered_apart<T>(e: &mut Elab<Native>, f: impl FnOnce(&mut Elab<Native>) -> Result<T>) -> Result<T> {
    let count = |e: &mut Elab<Native>, more: bool| {
        let runs = &mut Meta::<Native>::enter(e).expect("a proof's runtime").rt.host.in_diagnostic_run;
        if more { *runs += 1; } else { *runs -= 1; }
    };
    count(e, true);
    let out = f(e);
    count(e, false);
    out
}

/// Why a proof has to run in place whose replay dropped a module use (`note_dropped_uses`).
const LACKS_USES: &str = "it left out a module use that an earlier proof has too";
/// The same for a proof with a module use that something after it, in the module's process, dropped.
const DROPPED_AFTER: &str = "something after it left out a module use that it has too";
/// Why a proof has to run in place that wrote a cell of the module after something that follows the proof had read it.
const READ_BEFORE: &str = "something after it read a cell that it writes";
/// Why a proof has to run in place whose child read a cell of the module that then changed.
const READ_STALE: &str = "a cell that it read was still to change";
/// Why a proof with code has to run in place.
const OVERTAKEN: &str = "a definition after it could have used its code";

impl Compilation {
    fn capture(e: &Elab<Native>, terms: &mut TermRoots) -> Self {
        let groups = e.compile_queue.iter().map(|g| {
            let at = terms.names.len();
            terms.names.extend_from_slice(&g.names);
            let names = at..terms.names.len();
            let owner = g.realized_for.map(|n| { terms.names.push(n); terms.names.len() - 1 });
            let generator = g.generator.clone().map(|g| g.map(|n| { terms.names.push(n); terms.names.len() - 1 }));
            (names, g.errors, BranchSyntax::capture(&g.reference, &e.m.st, &e.file_text), owner, generator)
        }).collect();
        let inlines = e.inline_marks.iter().map(|&(n, k, b)| {
            terms.names.push(n);
            (terms.names.len() - 1, k, b)
        }).collect();
        let implementations = e.implemented_by.iter().map(|&(n, imp)| {
            let at = terms.names.len();
            terms.names.extend([n, imp]);
            (at, at + 1)
        }).collect();
        Self { groups, inlines, implementations }
    }

    fn finish(self, e: &mut Elab<Native>, lint: Option<&mut PendingCommandLint>, terms: &TermRoots, made: &[Const], owner: &Owner) -> Result<()> {
        if self.groups.is_empty() && self.inlines.is_empty() && self.implementations.is_empty() { return Ok(()); }
        // The compiler lets a definition use the code of equal terms in earlier ones. The definitions that the module
        // compiled since the statement did without this proof's. The proof's own code is the same whenever it is compiled
        // (`Leap.compileAtStatement`), and a realization's also where the module made it itself.
        let overtaken = |e: &Elab<Native>| terms.names.iter().any(|n| e.overtaken.contains(n));
        if overtaken(e) {
            proof_child::again_in_place(e.m.st_ref().names.display(owner.name).to_string(), OVERTAKEN);
        }
        // If two proofs realized the same declaration against the same
        // snapshot, only its first publication applies compiler attributes
        // and generates code. Treat the declaration group as a unit.
        let published = |n: &Name| made.iter().any(|c| c.name == *n);
        let groups: Vec<_> = self.groups.into_iter().filter_map(|(range, errors, reference, owner, generator)| {
            let names = terms.names[range].to_vec();
            if !names.iter().any(published) { return None; }
            Some(crate::elab::CompileGroup {
                names, errors, reference: reference.replay(&mut e.m.st), realized_for: owner.map(|i| terms.names[i]),
                generator: generator.map(|g| g.map(|i| terms.names[i])),
            })
        }).collect();
        let inline = self.inlines.into_iter().filter(|(i, _, _)| published(&terms.names[*i]))
            .map(|(i, k, b)| (terms.names[i], k, b)).collect();
        let implemented = self.implementations.into_iter().filter(|(i, _)| published(&terms.names[*i]))
            .map(|(i, j)| (terms.names[i], terms.names[j])).collect();
        let Some(lint) = lint else {
            // Still in the declaring command, before its compiler phase.
            e.compile_queue.extend(groups);
            e.inline_marks.extend(inline);
            e.implemented_by.extend(implemented);
            return Ok(());
        };
        let queue = std::mem::replace(&mut e.compile_queue, groups);
        let marks = std::mem::replace(&mut e.inline_marks, inline);
        let implementations = std::mem::replace(&mut e.implemented_by, implemented);
        let pos = std::mem::replace(&mut e.command_pos, lint.frame.command_pos);
        let scope = std::mem::replace(&mut e.command_scope, lint.frame.command_scope);
        std::mem::swap(&mut e.messages, &mut lint.messages);
        std::mem::swap(&mut e.task_logs, &mut lint.task_logs);
        let since: Vec<Name> = e.compiled[owner.compiled..].iter().map(|&(n, _)| n).collect();
        let set_since = |e: &mut Elab<Native>, names: &[Name]| {
            super::compilation::set_names(&mut Meta::<Native>::enter(e).ok_or("no proof runtime")?.rt, super::compilation::COMPILED_SINCE, names)
        };
        set_since(e, &since)?;
        e.takes_up_code = true;
        let result = hygiene::with_quot_scope(lint.frame.quot, || lint.saved_options.with(|| {
            e.with_ref(&lint.frame.top_ref, |e| e.lean_meta_compile())
        }));
        e.takes_up_code = false;
        set_since(e, &[])?;
        std::mem::swap(&mut e.task_logs, &mut lint.task_logs);
        std::mem::swap(&mut e.messages, &mut lint.messages);
        e.command_pos = pos;
        e.command_scope = scope;
        e.compile_queue = queue;
        e.inline_marks = marks;
        e.implemented_by = implementations;
        result.map_err(|ex| e.failure_text(ex))?;
        if overtaken(e) { proof_child::again_in_place(e.m.st_ref().names.display(owner.name).to_string(), OVERTAKEN); }
        Ok(())
    }
}

fn declaration_entry(record: &Record) -> Option<Name> {
    match record {
        Record::Tag(_, name) | Record::Reducibility { name, scope: None, .. }
        | Record::NoConfusion { name, .. } | Record::SparseCasesOn { name, .. }
        | Record::Matcher { name, .. } | Record::CongrKinds { name, .. }
        | Record::FunIndInfo { name, .. } | Record::StructuralRec { name, .. }
        | Record::MethodSpecs { name, .. } | Record::DeclRanges { name, .. } => Some(*name),
        _ => None,
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Effects {
    realized: Realized,
    compilation: Compilation,
    declarations: Arc<BranchDeclarations>,
    checks: Vec<(usize, Check)>,
    aux: Vec<Auxiliary>,
    main: usize,
    /// The module uses among the records that only the proof sees.
    own_uses: Vec<(usize, bool, bool)>,
    /// The module uses that belong in the proof only if an earlier one recorded them too (`note_dropped_uses`).
    dropped_uses: Vec<(usize, bool, bool)>,
}

/// Lean can add a dependency, run a native callback that adds another,
/// then report its own entry when the callback returns. The journal
/// records completion order. Preserve the checked extension's insertion
/// order within the proof as well as between proof branches.
fn proof_records(e: &mut Elab<Native>) -> Result<Vec<serde_json::Value>> {
    let mut logged: Vec<_> = e.effects.entries.iter().filter_map(Record::module_use).collect();
    let mut uses = Vec::new();
    if logged.len() > 1 {
        logged.reverse();
        let checked = e.checked_module_uses(logged.len()).map_err(|ex| e.failure_text(ex))?;
        if super::same_module_uses(&logged, &checked) { uses = checked; }
    }
    Ok(e.effects.entries.iter().map(|r| {
        if let Record::ExtraModUse { .. } = r && let Some((module, exported, meta)) = uses.pop() {
            Record::ExtraModUse { module, exported, meta }.to_json(&e.m.st.names)
        } else {
            r.to_json(&e.m.st.names)
        }
    }).collect())
}

impl Effects {
    fn capture(e: &mut Elab<Native>, main: usize, roots: &mut env::reader::Roots, uses_before: (usize, usize)) -> Result<Self> {
        e.publish_pending_entries();
        if !e.effects.parser.is_empty() || !e.effects.commands.is_empty() {
            return Err("proof branch produced a frontend command".into());
        }
        let mut terms = TermRoots::default();
        let realized = Realized::capture(e, &mut terms, roots)?;
        let compilation = Compilation::capture(e, &mut terms);
        let mut aux = Vec::new();
        let mut entries = Vec::new();
        let [before, after] = e.drain_aux_decls_around(main);
        let main = before.len();
        for mut a in before.into_iter().chain(after) {
            a.ty = crate::env::strip_unexported_mdata(&mut e.m.st, a.ty);
            a.value = crate::env::strip_unexported_mdata(&mut e.m.st, a.value);
            let (c, refusal) = e.prepare_publication(a.constant(), a.kernel_replacement.take().map(|r| *r))
                .map_err(|ex| e.failure_text(ex))?;
            let refusal = refusal.map(|r| Box::new(r.map(
                |axiom| CheckedAxiom::capture(axiom, &mut terms), |v| roots.add(v.ref_handle()),
            )));
            let name = terms.names.len();
            terms.names.push(c.name);
            let start = terms.names.len();
            terms.names.extend(c.lparams.iter().copied());
            let levels = start..terms.names.len();
            let start = terms.names.len();
            let kind = if matches!(c.kind, crate::env::Kind::Axiom) {
                crate::elab::decl::AuxKind::Axiom
            } else {
                if let Block::Mutual(all) = a.all { terms.names.extend(all); }
                a.kind
            };
            let block = start..terms.names.len();
            let ty = terms.exprs.len();
            terms.exprs.push(c.ty);
            let value = terms.exprs.len();
            terms.exprs.push(c.eager_value().unwrap_or(c.ty));
            let reference = e.command.decl_refs.get(&a.name).map(|r| BranchSyntax::capture(r, &e.m.st, &e.file_text));
            entries.push(BranchDeclaration { name, levels, block, kind, ty, value,
                unsafe_: c.unsafe_, partial: a.partial, exported: a.exported });
            aux.push(Auxiliary {
                limit: a.check_limit, reference, refusal,
                suppressed: e.command.suppressed_decls.contains(&a.name),
                realized: e.branch_realized.contains(&a.name),
            });
        }
        let checks = e.decl_kernel.iter().map(|(&n, pos)| {
            let name = terms.names.len();
            terms.names.push(n);
            (name, Check {
                marker_id: pos.marker_id, seq: pos.seq, msg_pos: pos.msg_pos,
                inherited: pos.inherited_log.as_ref().map(|l| roots.add(l.0.borrow().erase())),
            })
        }).collect();
        let mut packed = |uses: Vec<crate::elab::command_state::ModUse>| uses.into_iter().map(|(module, exported, meta)| {
            terms.names.push(module);
            (terms.names.len() - 1, exported, meta)
        }).collect::<Vec<_>>();
        let (own_uses, dropped_uses) = { let (own, dropped) = super::proof_uses_since(uses_before); (packed(own), packed(dropped)) };
        let records = proof_records(e)?;
        let declarations = Arc::new(BranchDeclarations {
            terms: BranchTerms::relative(&e.m.st, &terms), entries, records, realizations: Arc::clone(&realized.packet),
        });
        Ok(Self { realized, compilation, declarations, checks, aux, main, own_uses, dropped_uses })
    }

    /// Whether the module has a use by now that the proof dropped for want of it.
    fn lacks_uses(&self, e: &mut Elab<Native>) -> Result<bool> {
        if self.dropped_uses.is_empty() { return Ok(false); }
        let there = e.checked_module_uses(usize::MAX).map_err(|ex| e.failure_text(ex))?;
        let terms = self.declarations.terms.replay(&mut e.m.st);
        Ok(self.dropped_uses.iter().any(|&(i, exported, meta)| there.contains(&(terms.names[i], exported, meta))))
    }

    fn install(self, e: &mut Elab<Native>, mut lint: Option<&mut PendingCommandLint>, index: usize, owner: &Owner,
        limit: crate::kernel::worker::CheckLimit, values: &[Obj]) -> Result<Published> {
        let name = owner.name;
        let Published { mut constants, reused, mut no_index, mut records } = self.realized.install_constants(e)?;
        let realized = constants.iter().map(|c| c.name).collect();
        let terms = self.declarations.terms.replay(&mut e.m.st);
        constants.reserve(self.aux.len() + 1);
        let mut aux = self.declarations.entries.iter().zip(self.aux);
        let mut refusals = Vec::new();
        let private = e.m.modules.as_ref().is_some_and(|m| m.current.and_then(|id| m.exported_form(id, index)) == Some(Exported::Absent));
        for position in 0..=aux.len() {
            if position == self.main {
                if e.m.finish_theorem(index) {
                    e.m.limit_pending_declarations(&[name], limit.heartbeats, limit.max_rec_depth);
                }
                constants.push(e.m.env.at_eager(index).clone());
                continue;
            }
            let (entry, a) = aux.next().ok_or("missing auxiliary")?;
            let c = entry.constant(&terms);
            let n = c.name;
            if !a.realized && e.m.sees_name_in_view(n) { return Err(format!("proof auxiliary already exists: {}", e.m.st.names.display(n))); }
            if let Some(r) = a.reference {
                let r = r.replay(&mut e.m.st);
                e.command.decl_refs.insert(n, r.clone());
                if let Some(lint) = &mut lint { lint.command.decl_refs.insert(n, r); }
            }
            if a.suppressed {
                e.command.suppressed_decls.insert(n);
                if let Some(lint) = &mut lint { lint.command.suppressed_decls.insert(n); }
            }
            let export = if private && !a.realized { Exported::Absent } else { entry.exported };
            if let Some(refusal) = a.refusal {
                refusals.push((constants.len(), export, refusal));
            }
            // The proof already captured the declaration's source site,
            // task log and namespace entries. Publish just its constant.
            if a.realized {
                e.publish_realized_const(c, export).map_err(|ex| e.failure_text(ex))?;
                constants.push(e.effects.consts.pop().expect("published realization"));
            } else {
                e.m.add_const(c, export);
                e.m.env.take_over(n, name, index);
                constants.push(e.m.env.get_eager(n).expect("published auxiliary").clone());
            }
            let limit = a.limit.unwrap_or(limit);
            e.m.limit_pending_declarations(&[n], limit.heartbeats, limit.max_rec_depth);
        }
        for (position, export, refusal) in refusals {
            let n = constants[position].name;
            let refusal = refusal.map(|axiom| axiom.read(n, &terms), |v| env::State::of(values[v].borrow()));
            if let Some(axiom) = e.apply_refusal(n, export, refusal).map_err(|ex| e.failure_text(ex))? {
                constants[position] = axiom;
            }
        }
        let checks = match &mut lint {
            Some(lint) => &mut lint.decl_kernel,
            None => &mut e.decl_kernel,
        };
        place_checks(checks, self.checks, &terms.names, values)?;
        let mut own_uses: Vec<_> = self.own_uses.iter().map(|&(i, exported, meta)| (terms.names[i], exported, meta)).collect();
        self.realized.install(e, lint.as_deref_mut(), &terms, values, &realized)?;
        let branch: std::sync::Arc<[Name]> = constants.iter().map(|c| c.name).collect();
        e.command.proof_branches.insert(name, branch.clone());
        if let Some(lint) = &mut lint { lint.command.proof_branches.insert(name, branch); }
        for raw in &self.declarations.records {
            let record = Record::from_value(&mut e.m.st.names, raw)?;
            let exports = e.command.exports_declaration_entry(&record);
            // A declaration registration travels with its installation.
            // Replaying it for a second proof duplicates the extension
            // entry, even if the native lookup happens to be a map.
            if let Some(owner) = declaration_entry(&record)
                && reused.iter().any(|r| r.name == owner) {
                // A later command can already have installed the native
                // entry. The first request in source order still owns the
                // position of the exported map or tag registration.
                if exports && (record.declaration_key().is_some() || matches!(record, Record::Reducibility { scope: None, .. })) {
                    records.push(record);
                }
                continue;
            }
            if let Record::ExtraModUse { module, exported, meta } = record {
                let key = (module, exported, meta);
                if super::dropped_after(key, index) {
                    proof_child::again_in_place(e.m.st_ref().names.display(name).to_string(), DROPPED_AFTER);
                }
                let Some(i) = own_uses.iter().position(|&used| used == key) else {
                    // The rest of the file sees what a realization recorded.
                    e.m.log_entry(&record);
                    e.m.meta_env_modified();
                    if exports { records.push(record); }
                    continue;
                };
                own_uses.swap_remove(i);
                let start = &owner.job.frame.command.mod_uses;
                e.command.mod_uses.merge_proof(key, name, start);
                if let Some(lint) = &mut lint { lint.command.mod_uses.merge_proof(key, name, start); }
                e.m.log_entry(&record);
                super::note_proof_use(key);
                e.m.meta_env_modified();
            } else {
                if let Record::Tag(crate::record::Tag::Meta, n) = record { e.command.marked_meta.insert_at(n, crate::record::MODULE_LAYER); }
                e.m.add_entry(&record);
            }
            if exports { records.push(record); }
        }
        let auxiliaries: Vec<Name> = constants.iter().map(|c| c.name).filter(|&n| e.m.env.theorem_of(n).is_some_and(|(theorem, ..)| theorem == name)).collect();
        env::bind_beside(&mut Meta::<Native>::enter(e).ok_or("no proof runtime")?.rt, name, &auxiliaries);
        self.compilation.finish(e, lint, &terms, &constants, owner)?;
        // The header and its attributes were indexed by the owner at
        // command end. Index the auxiliaries as soon as they are visible.
        for n in e.no_index_theorems(&constants) {
            if n == name { continue; }
            let keys = e.no_index_records(n).map_err(|ex| e.failure_text(ex))?;
            no_index.extend(keys);
        }
        Ok(Published { constants, reused, no_index, records })
    }
}

impl Input {
    pub(in crate::elab) fn capture<C: Core>(e: &mut Elab<C>) -> Result<Self> {
        let command = e.command.clone();
        let module = e.module;
        let mut roots = env::reader::Roots::default();
        let tasks_before = e.messages.snapshot_tasks.as_ref().map_or(0, |t| t.len());
        let opts = *e.m.opts();
        let position = e.command_pos;
        let scope = e.command_scope;
        let reference = e.get_ref().clone();
        let suppress = e.suppress_elab_errors;
        let parser = e.parser_view.clone();
        let quotation = hygiene::save_quot_scope();
        let mut layer = Meta::<C>::enter(e).ok_or("no proof runtime")?;
        let rt = &mut layer.rt;
        rt.adopt_changed_cells()?;
        env::check_carried_cells(rt)?;
        let frozen = env::freeze_current(rt, module).map_err(|Trap(t)| t)?;
        let frame = Frame {
            command, opts, position, scope, quotation, reference, suppress, parser,
            messages: LogRoots::proof_parent(&rt.elab().messages, &mut roots),
            frozen: roots.add(frozen.borrow()),
            info_epoch: info::reserve_epoch(rt),
        };
        Ok(Self { roots: roots.into_values(), frame, tasks_before })
    }

    pub(in crate::elab) fn submit<C: Core>(
        self, e: &mut Elab<C>, body: ProofBody, index: usize, name: Name, reply: proof_child::Receiver,
    ) -> Result<(Proof, Pending)> {
        let lane = e.proof_readers.clone().expect("proof pool");
        let limit = crate::kernel::worker::Limits::from_options(e.m.opts()).check_limit();
        let header_records = e.effects.entries.iter().count();
        let header_revision = super::record_revision();
        let epoch = self.frame.info_epoch;
        let job = Rc::new(Job { frame: self.frame, body });
        let options = options::SavedOptions::capture();
        let compiled = e.compiled.len();
        let reply = Arc::new(reply);
        let source = Arc::clone(&reply);
        let proof = Proof::remote(move || source.proof.with(|r| match r {
            Ok((output, _)) => Ok(output.take_proof()),
            Err(_) => Err(()),
        }));
        let mut layer = Meta::<C>::enter(e).ok_or("no proof runtime")?;
        let linter_states = super::LinterStates::read(&mut layer.rt).ok();
        let cells = layer.rt.shared_ref_state().map(|(state, _)| Arc::clone(state)).ok_or("the module's cells")?;
        cells.set_open(true);
        let (forked, refused) = (cells.time(), layer.rt.host.proofs.refused);
        let queued = std::mem::take(&mut layer.rt.host.proofs.queued);
        let m = &mut layer.rt.elab().m;
        let mut header: Vec<Name> = queued.into_iter().filter(|&n| m.branch_installation(n).is_some()).collect();
        header.extend(m.engine().kernel_pending.iter());
        let owner = Rc::new(Owner {
            linter_states, name, index, limit, job, compiled, published: Default::default(), forked, refused, seen: Default::default(), file: Arc::clone(&lane.file), roots: self.roots, proof: proof.clone(),
            header: header.into(), options, completed: RefCell::default(),
            reply: RefCell::new(Some(reply)),
        });
        layer.rt.host.proofs.add(&owner);
        drop(layer);
        e.info.proof_epoch = Some(epoch);
        Ok((proof, Pending {
            index, name, header_records, header_revision, owner, goals_accomplished: None,
            tasks_before: self.tasks_before, installed: None,
        }))
    }
}

/// Each proof has one immutable input. Its owning runtime retains the
/// original roots until the last demand for the command has completed.
struct Job {
    frame: Frame,
    body: ProofBody,
}

impl Job {
    fn setup(&self, e: &mut Elab<Native>, values: &[Obj]) -> Result<()> {
        let frame = &self.frame;
        e.command = frame.command.clone();
        e.command_pos = frame.position;
        e.command_scope = frame.scope;
        e.commands_running = 1;
        e.defer_task_logs = true;
        e.info_readers = 1;
        e.messages = frame.messages.read(values)?;
        e.suppress_elab_errors = frame.suppress;
        e.parser_view = frame.parser.clone();
        e.replace_ref(frame.reference.clone());
        e.m.opts = frame.opts;
        Ok(())
    }

    fn run(&self, rt: &mut Runtime, name: Name, options: &options::SavedOptions) -> Result<(Output, env::reader::Roots)> {
        let position = Obj::<Nat>::small(self.frame.position as usize);
        drop(lean_rt::calls::set_command_pos(rt, position, Erased).map_err(|Trap(t)| t)?);
        hygiene::with_quot_scope(self.frame.quotation, || options.with(|| {
            let states = env::carried_states(rt);
            let e = rt.elab();
            let uses_before = super::proof_uses_len();
            let proof = self.body.run(e).map_err(|x| e.failure_text(x))?;
            let altered = env::altered(&mut Meta::<Native>::enter(e).ok_or("no proof runtime")?.rt, &states).map_err(|Trap(t)| t)?;
            if let Some(ext) = altered {
                proof_child::again_in_place(e.m.st_ref().names.display(name).to_string(), &format!("{}{ext}", proof_child::ALTERS));
            }
            // A proof's matcher declarations enter the environment before
            // the enclosing clique registers its recursive tags.
            e.commit_aux_info();
            e.publish_pending_entries();
            if let Some(proof) = &proof {
                for group in &proof.groups {
                    e.begin_predef_group(group).map_err(|ex| e.failure_text(ex))?;
                }
            }
            let main = proof.as_ref().map_or(usize::MAX, |p| p.aux_before);
            let (mut output, roots) = Output::capture(e, self.frame.info_epoch, main, uses_before)?;
            if let Some(proof) = proof {
                output.goals_accomplished = self.frame.opts.in_server && !e.task_had_err_or_sorry
                    && !e.has_sorry(proof.ty) && !e.has_sorry(proof.value);
                let value = crate::env::strip_unexported_mdata(e.m.st(), proof.value);
                output.value = Some(BranchTerms::relative(e.m.st_ref(), &TermRoots {
                    exprs: vec![value], ..Default::default()
                }));
            }
            Ok((output, roots))
        }))
    }
}

/// Only the owner retains the original objects and can touch initialized
/// references. A full declaration lookup can demand a body before its
/// source-order turn to submit the check.
struct Owner {
    name: Name,
    index: usize,
    limit: crate::kernel::worker::CheckLimit,
    reply: RefCell<Option<Arc<proof_child::Receiver>>>,
    job: Rc<Job>,
    file: Arc<command_runtime::File>,
    /// The declarations before the proof that the kernel may not have yet, in source order.
    header: crate::shared::Shared<Vec<Name>>,
    roots: Vec<env::State>,
    options: options::SavedOptions,
    proof: Proof,
    completed: RefCell<Option<Result<(Output, Vec<Obj>)>>>,
    /// The stateful linters' states at the statement, where the child began.
    linter_states: Option<super::LinterStates>,
    /// How much of [`Elab::compiled`] there was at the statement.
    compiled: usize,
    published: std::cell::Cell<bool>,
    /// When its child was forked, for the module's cells (`SharedRefState::time`), and how many declarations the kernel had
    /// refused then.
    forked: u64,
    refused: usize,
    /// The cells of the module that its proof read.
    seen: RefCell<Vec<usize>>,
}

impl Owner {
    fn resolve(&self, rt: &mut Runtime) -> Result<()> {
        if let Some(result) = self.completed.borrow().as_ref() {
            return result.as_ref().map(|_| ()).map_err(Clone::clone);
        }
        proof_child::note_again(&rt.elab().m.st_ref().names.display(self.name).to_string(), false);
        let cells = rt.shared_ref_state().map(|(state, _)| Arc::clone(state)).ok_or("the module's cells")?;
        let outer = cells.begin_late(self.forked);
        let mut result = self.run(rt);
        if cells.end_late(outer) {
            proof_child::again_in_place(rt.elab().m.st_ref().names.display(self.name).to_string(), READ_BEFORE);
        }
        let value = result.as_mut().ok().and_then(|(out, _)| out.take_proof());
        self.proof.finish_on_owner(value);
        let status = result.as_ref().map(|_| ()).map_err(Clone::clone);
        *self.completed.borrow_mut() = Some(result);
        status
    }

    /// Only the kernel may advance ahead of the driver. Read the same
    /// immutable packet that publication will consume, without installing
    /// resources or touching the caller's command, messages or extension log.
    fn submit(&self, e: &mut Elab<Native>) -> Result<()> {
        e.m.select_kernel_branch();
        let Some(kernel) = &e.m.kernel else { return Ok(()) };
        if kernel.proof_staged(&e.m.env, self.name, self.index) { return Ok(()); }
        let local = self.completed.borrow();
        let mut reply = self.reply.borrow_mut();
        let output = if let Some(result) = local.as_ref() {
            &result.as_ref().map_err(Clone::clone)?.0
        } else {
            let Some(reply) = reply.as_mut() else { return Ok(()) };
            let reply = Arc::clone(reply);
            return reply.proof.with(|r| self.stage(e, &r.as_ref().map_err(Clone::clone)?.0));
        };
        self.stage(e, output)
    }

    fn stage(&self, e: &mut Elab<Native>, output: &Output) -> Result<()> {
        use crate::elab::command::Refusal;
        let effects = &output.effects;
        let mut realized = effects.realized.declarations(e)?;
        for c in &mut realized {
            // A realization can also be present in a later header.
            if e.m.sees_name_in_view(c.name) {
                let i = e.m.branch_installation(c.name).ok_or("missing proof realization")?;
                *c = e.m.env.at(&e.m.st, i as usize).clone();
            }
        }
        let mut staged = Vec::new();
        let terms = effects.declarations.terms.read(&e.m.st);
        let mut aux = effects.declarations.entries.iter().zip(&effects.aux);
        for position in 0..=aux.len() {
            if position == effects.main {
                if !e.m.env.is_commit_abandoned(self.index) {
                    let theorem = e.m.env.completed_theorem(&e.m.st, self.index).ok_or("missing proof value")?;
                    staged.push((theorem, self.limit));
                }
                continue;
            }
            let (entry, a) = aux.next().ok_or("missing auxiliary")?;
            let c = match a.refusal.as_deref() {
                Some(Refusal::Checked { axiom, .. } | Refusal::Malformed { replacement: Some(axiom), .. }) =>
                    axiom.read(terms.names[entry.name], &terms),
                _ => entry.constant(&terms),
            };
            staged.push((c, a.limit.unwrap_or(self.limit)));
        }
        let m = &mut e.m;
        let mut header = Vec::with_capacity(self.header.len());
        for &name in &self.header {
            let i = m.branch_installation(name).ok_or("missing statement auxiliary")?;
            header.push(m.env.at(&m.st, i as usize));
        }
        m.kernel.as_mut().expect("proof kernel").submit_proof(&mut m.st, &m.env, &header, &realized, &staged)
    }

    /// Run the proof here. What it asks of the kernel comes after the proofs before it, and before the later ones.
    fn run(&self, rt: &mut Runtime) -> Result<(Output, Vec<Obj>)> {
        let outer = rt.host.proofs.running.replace(self.index);
        let result = self.run_body(rt);
        rt.host.proofs.running = outer;
        result
    }

    fn run_body(&self, rt: &mut Runtime) -> Result<(Output, Vec<Obj>)> {
        // An initialized cell cannot change until the speculative
        // readers, including jobs awaiting this proof, have released it.
        let (gate, _) = rt.shared_ref_state().ok_or("proof outside its reader pool")?;
        let gate = Arc::clone(gate);
        let active = rt.tasks.is_active();
        rt.tasks.set_active(false);
        if !gate.is_forked() { gate.retire_and_wait(); }
        rt.tasks.set_active(active);
        let values = self.roots.iter().map(|s| s.ref_handle().to_owned()).collect::<Vec<_>>();
        with_owner_context(rt, &self.file, values[self.job.frame.frozen].borrow(), &self.header, |rt| {
            // This proof can perform synchronous kernel work before
            // the driver returns to its publication queue.
            if !proof_child::in_child() { Owners::submit_prefix(rt)?; }
            self.job.setup(rt.elab(), &values).map_err(Trap)?;
            let (out, roots) = self.job.run(rt, self.name, &self.options).map_err(Trap)?;
            // Promote every root before closing the proof's handle
            // frame. Retain the graph as a unit to preserve sharing.
            let roots = Obj::array(roots.into_values().into_iter().map(env::State::into_obj));
            let roots = env::retain_value(rt, roots.borrow())?;
            let values = (0..roots.borrow().array_size()).map(|i| roots.borrow().array_get(i).to_owned()).collect();
            Ok((out, values))
        })
    }
}

fn streams(rt: &mut Runtime) -> Result<[usize; 3]> { lean_rt::prims::io::standard_streams(rt).map_err(|Trap(t)| t) }

/// Whether a child has the standard streams that it began with. No packet carries others.
fn same_streams(e: &mut Elab<Native>, before: [usize; 3]) -> Result<()> {
    let now = streams(&mut Meta::<Native>::enter(e).ok_or("no proof runtime")?.rt)?;
    if now == before { Ok(()) } else { Err("it replaced a standard stream".into()) }
}

/// The linters' states before a child lints its command.
pub(crate) struct ChildLint { states: super::LinterStates, quality: usize, streams: [usize; 3] }

impl ChildLint {
    pub(crate) fn begin(e: &mut Elab<Native>) -> Result<Self> {
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        let rt = &mut layer.rt;
        let quality = super::frontend_linter_value(rt, super::FRONTEND_LINTER_REFS[2])?.borrow().as_array().map_or(0, |a| a.len());
        Ok(Self { states: super::LinterStates::read(rt)?, quality, streams: streams(rt)? })
    }

    /// The owner keeps what the linters leave for later commands. A child may only leave it as it was.
    fn end(self, e: &mut Elab<Native>) -> Result<()> {
        same_streams(e, self.streams)?;
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        let rt = &mut layer.rt;
        if !super::LinterStates::read(rt)?.same(&self.states) { return Err("a linter changed its state".into()); }
        if super::linted_code_quality(rt, self.quality)? { return Err("a linter logged a code quality entry".into()); }
        Ok(())
    }
}

/// End a child with its command's messages, unless it did what only the owner may.
pub(crate) fn end_child(e: &mut Elab<Native>, log: Result<(ChildLint, crate::elab::log::RenderedLog)>) -> ! {
    let result = log.and_then(|(lint, log)| { lint.end(e)?; may_send(e)?; Ok((log, observed(e), seen_cells(e)?)) });
    proof_child::end(result)
}

fn may_send(e: &mut Elab<Native>) -> Result<()> {
    if e.m.kernel_missed { return Err("it needs a kernel query".into()); }
    let layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
    match layer.rt.shared_ref_state().and_then(|(state, _)| state.interruption()) {
        Some(reason) => Err(reason.into()),
        None => Ok(()),
    }
}

/// In a child: the cells of the module that it read.
fn seen_cells(e: &mut Elab<Native>) -> Result<Vec<usize>> {
    let layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
    Ok(layer.rt.shared_ref_state().map(|(cells, _)| cells.seen()).ok_or("the module's cells")?)
}

/// What this process observed since the last time, and observe on.
fn observed(e: &mut Elab<Native>) -> command_runtime::Observations {
    let mut layer = Meta::<Native>::enter(e).expect("a proof's runtime");
    let observing = layer.rt.io.is_observing_active();
    let seen = command_runtime::Observations::take(&mut layer.rt);
    if observing { layer.rt.io.start_observing(None); }
    seen
}

/// In a proof's child: how far the lists reached at the fork that the proof extends.
pub(in crate::elab) struct Child {
    consts: usize, entries: usize, parser: usize, commands: usize, queue: usize, inlines: usize, implemented: usize,
    own_uses: (usize, usize),
    realized: rustc_hash::FxHashSet<Name>,
    kernel: rustc_hash::FxHashSet<Name>,
    states: env::CarriedStates,
    streams: [usize; 3],
}

impl Child {
    pub(in crate::elab) fn enter<C: Core>(e: &mut Elab<C>) -> Self {
        let e = (e as &mut dyn std::any::Any).downcast_mut::<Elab<Native>>().expect("a native proof");
        e.m.leave_kernel();
        e.m.st.mark_fork();
        drop(observed(e));
        let states = {
            let mut layer = Meta::<Native>::enter(e).expect("a proof's runtime");
            let state = layer.rt.shared_ref_state().map(|(state, _)| state.forked()).expect("the module's cells");
            layer.rt.set_shared_refs(state, lean_rt::interp::SharedRefRole::Reader);
            (env::carried_states(&layer.rt), streams(&mut layer.rt).expect("the standard streams"))
        };
        let (states, streams) = states;
        Self {
            consts: e.effects.consts.len(), entries: e.effects.entries.len(), parser: e.effects.parser.len(),
            commands: e.effects.commands.len(), queue: e.compile_queue.len(), inlines: e.inline_marks.len(),
            implemented: e.implemented_by.len(), own_uses: super::proof_uses_len(), realized: e.unlinted_realizations.clone(),
            kernel: e.decl_kernel.keys().copied().collect(), states, streams,
        }
    }

    /// Send the elaborated `proof` to the owner. The process that does so consumes the lists. This one goes on.
    pub(in crate::elab) fn send<C: Core>(&self, e: &mut Elab<C>, proof: &crate::elab::decl::Elaborated) {
        let e = (e as &mut dyn std::any::Any).downcast_mut::<Elab<Native>>().expect("a native proof");
        if proof_child::fork_sender() {
            let result = self.take(e, proof).and_then(|output| { may_send(e)?; Ok((output, observed(e))) });
            proof_child::send(result);
        }
        drop(observed(e));
    }

    fn take(&self, e: &mut Elab<Native>, proof: &crate::elab::decl::Elaborated) -> Result<Output> {
        let altered = env::altered(&mut Meta::<Native>::enter(e).ok_or("no proof runtime")?.rt, &self.states).map_err(|Trap(t)| t)?;
        if let Some(ext) = altered { return Err(format!("{}{ext}", proof_child::ALTERS)); }
        same_streams(e, self.streams)?;
        if proof_child::none_answers() { return Err("a test wants the owner to run it".into()); }
        e.effects.consts.drain(..self.consts);
        let own = e.effects.entries.split_off(self.entries);
        e.effects.entries.truncate(0);
        e.effects.entries.extend_tagged(&own);
        e.effects.parser.drain(..self.parser.min(e.effects.parser.len()));
        e.effects.commands.drain(..self.commands.min(e.effects.commands.len()));
        e.compile_queue.drain(..self.queue);
        e.inline_marks.drain(..self.inlines);
        e.implemented_by.drain(..self.implemented);
        e.unlinted_realizations.retain(|n| !self.realized.contains(n));
        e.decl_kernel.retain(|n, _| !self.kernel.contains(n));
        e.commit_aux_info();
        e.publish_pending_entries();
        for group in &proof.groups { e.begin_predef_group(group).map_err(|ex| e.failure_text(ex))?; }
        let mut roots = env::reader::Roots::default();
        let effects = Effects::capture(e, proof.aux_before, &mut roots, self.own_uses)?;
        if effects.aux.iter().any(|a| a.refusal.is_some()) { return Err("a refused declaration".into()); }
        // Later requests report what a realization logged once more, from an object of this process.
        let logs = roots.into_values();
        let logs: Vec<_> = effects.realized.memos.iter().filter_map(|m| m.task).map(|i| logs[i].ref_handle().to_owned()).collect();
        let logs = Obj::array(logs.into_iter()).downcast::<lean_rt::view::Array<lean_rt::obj::Any>>()?;
        if !logs.borrow().is_empty() {
            let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
            let messages = lean_rt::calls::snapshot_messages(&mut layer.rt, logs, Erased).map_err(|Trap(t)| t)?;
            if !messages.borrow().is_empty() { return Err("a realization logged something".into()); }
        }
        let value = crate::env::strip_unexported_mdata(&mut e.m.st, proof.value);
        let value = Some(BranchTerms::relative(&e.m.st, &TermRoots { exprs: vec![value], ..Default::default() }));
        Ok(Output { value, goals_accomplished: false, trees: Vec::new(), messages: LogRoots::default(), effects, seconds: proof_child::sent_time(), seen: seen_cells(e)? })
    }
}

/// Where the messages of a command come from whose proof a child elaborated.
pub(crate) struct ChildLog {
    log: Arc<proof_child::Part<proof_child::Log>>,
    owner: Rc<Owner>,
    tasks_before: usize,
}

impl ChildLog {
    pub(crate) fn ready(&self) -> bool { self.log.ready() }

    /// The child's messages, or none when the owner has to lint the command: when the linters of an earlier command left
    /// another state than the child started from, a cell changed that the child read, or the kernel refused a declaration
    /// before the proof that the child took for good.
    pub(crate) fn take(&self, e: &mut Elab<Native>, lint: &PendingCommandLint) -> Option<crate::elab::log::RenderedLog> {
        self.check(e, lint).inspect_err(|why| if proof_child::every() {
            eprintln!("{} linted again: {why}", e.m.st_ref().names.display(self.owner.name));
        }).ok()
    }

    fn check(&self, e: &mut Elab<Native>, lint: &PendingCommandLint) -> Result<crate::elab::log::RenderedLog> {
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        let rt = &mut layer.rt;
        if !super::LinterStates::read(rt)?.same(self.owner.linter_states.as_ref().ok_or("no linter states")?) {
            return Err("a stateful linter's state changed".into());
        }
        if rt.host.proofs.refused != self.owner.refused { return Err("the kernel refused a declaration before it".into()); }
        let (log, observed, seen) = self.log.take()?;
        if rt.shared_ref_state().ok_or("the module's cells")?.0.written_since(&seen, self.owner.forked, false) {
            return Err("a cell that it read changed".into());
        }
        // The module's linters run on every command at its end.
        let collected = lint.saved_options.with(|| {
            let opts = options::caller_scope(rt, &lint.command.scope.options)?;
            let r = lean_rt::calls::collect_guarded_command(rt, lint.info.stx.clone(), opts, super::trace_classes(), Erased)?;
            super::io_value(rt, r, "the command's syntax")
        }).map_err(|Trap(t)| t)?;
        if collected.borrow().unbox() == 0 { return Err("the module's own linters see the command".into()); }
        observed.merge(rt);
        Ok(log)
    }

    /// Elaborate the published proof once more from its frozen state, for the linters' trees.
    pub(crate) fn redo(self, e: &mut Elab<Native>, lint: &mut PendingCommandLint) -> Result<()> {
        proof_child::note_again(&e.m.st.names.display(self.owner.name).to_string(), true);
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        // Its messages would tell of cells as they are now.
        if layer.rt.shared_ref_state().is_some_and(|(cells, _)| cells.written_since(&self.owner.seen.borrow(), self.owner.forked, false)) {
            proof_child::again_in_place(layer.rt.elab().m.st_ref().names.display(self.owner.name).to_string(), READ_STALE);
        }
        let (output, values) = self.owner.run(&mut layer.rt)?;
        drop(layer);
        // The tasks of this run have markers of their own.
        let names = output.effects.declarations.terms.read(&e.m.st).names;
        place_checks(&mut lint.decl_kernel, output.effects.checks, &names, &values)?;
        let tasks = output.messages.read(&values)?.snapshot_tasks;
        let trees = output.trees.into_iter().map(|i| values[i].clone().downcast()).collect::<Result<Vec<_>>>()?;
        insert_proof(lint, tasks, trees, self.tasks_before)
    }
}

/// Where a kernel refusal of each of the proof's declarations belongs: its marker in the proof's tasks.
fn place_checks(
    into: &mut rustc_hash::FxHashMap<Name, crate::elab::DeclKernelPos>, checks: Vec<(usize, Check)>, names: &[Name], values: &[Obj],
) -> Result<()> {
    for (i, check) in checks {
        into.insert(names[i], crate::elab::DeclKernelPos {
            async_check: true, task_logs_at: 0, marker_id: check.marker_id, seq: check.seq,
            msg_pos: check.msg_pos,
            inherited_log: check.inherited.map(|i| values[i].clone().downcast().map(super::LeanMessageLog)).transpose()?,
        });
    }
    Ok(())
}

/// The proof's tasks and trees at their place in its command.
fn insert_proof(lint: &mut PendingCommandLint, tasks: Option<super::LeanSnapshotTasks>, trees: Vec<Obj<lean_rt::views::InfoTree>>, at: usize) -> Result<()> {
    if let Some(tasks) = tasks {
        let outer = lint.messages.snapshot_tasks.take();
        let mut all: Vec<_> = outer.iter().flat_map(|t| (0..t.len()).map(|i| t.get_owned(i))).collect();
        all.splice(at..at, (0..tasks.len()).map(|i| tasks.get_owned(i)));
        lint.messages.snapshot_tasks = Some(super::LeanSnapshotTasks::from_vec(all));
    }
    lint.info.finish_proof(trees)
}

fn command_position(rt: &mut Runtime) -> Result<Obj<Nat>> {
    let f = rt.find_str(super::COMMAND_POS_REF).ok_or("missing command position")?;
    let cell = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
    Ok(cell.borrow().as_any_ref().ok_or("invalid command position")?.get_owned().downcast::<Nat>()?)
}

/// The caller can be a realization with a fresh elaborator. Enter the
/// proof's file and restore the active Lean command on either exit.
pub(super) fn with_owner_context<T>(
    rt: &mut Runtime, file: &command_runtime::File, frozen: lean_rt::obj::Ref<'_>,
    header: &crate::shared::Shared<Vec<Name>>,
    run: impl FnOnce(&mut Runtime) -> lean_rt::interp::R<T>,
) -> Result<T> {
    let position = command_position(rt)?;
    let hb = rt.elab().m.enter_realization_heartbeats();
    let prev_proof_epoch = rt.host.proof_run_epoch.take();
    let handles = rt.host.hs.suspend_declaration();
    let result = env::with_command_context(rt, frozen,
        |e, outer| {
            e.m.independent_proof_locals(&mut outer.m);
            // The statement's auxiliaries can reach a synchronous kernel
            // operation before the driver submits the command.
            e.m.kernel_pending = header.clone();
            file.install(e);
        },
        run,
        |_, _| {},
    );
    rt.host.hs.resume_declaration(handles);
    rt.host.proof_run_epoch = prev_proof_epoch;
    rt.elab().m.leave_realization_heartbeats(hb);
    drop(lean_rt::calls::set_command_pos(rt, position, Erased).map_err(|Trap(t)| t)?);
    result.map_err(|Trap(t)| t)
}

#[derive(Default)]
pub(super) struct Owners {
    jobs: std::collections::VecDeque<Weak<Owner>>,
    // A resumed body owns its original position, even inside a callback
    // using another environment. It can only demand its predecessors.
    running: Option<usize>,
    /// The declarations after the last job that wait behind it in the driver.
    queued: Vec<Name>,
    /// How many declarations of the module the kernel has refused so far.
    refused: usize,
}

/// The kernel refused `n` declarations of a command whose linters are due.
pub(crate) fn note_refusals(e: &mut Elab<Native>, n: usize) {
    if n != 0 && let Some(mut layer) = Meta::<Native>::enter(e) { layer.rt.host.proofs.refused += n; }
}

impl Owners {
    /// Whether a proof runs in a child, or has run in one and isn't taken over yet.
    pub(super) fn any_open(&self) -> bool {
        self.running.is_some() || self.jobs.iter().filter_map(Weak::upgrade).any(|job| job.reply.borrow().is_some())
    }
}

enum Demand { Kernel, Effects }

pub(in crate::elab) fn resolve_nested<C: Core>(e: &mut Elab<C>, n: Name) {
    if !e.m.env().has_pending_theorems() || e.m.st_ref().names.is_reader()
        || e.m.branch_installation(n).is_some() || e.m.proof_parent(n).is_none()
    {
        return;
    }
    if let Some(mut layer) = Meta::<C>::enter(e) {
        // The task retains any error for its own command. Resolution
        // itself reports candidates, including on failure.
        let _ = Owners::nested(&mut layer.rt, n);
    }
}

/// Note `names`, which the driver submits once the proofs before them are done.
pub(crate) fn queue(e: &mut Elab<Native>, names: &[Name]) {
    if let Some(mut layer) = Meta::<Native>::enter(e) { layer.rt.host.proofs.queued.extend_from_slice(names); }
}

impl Owners {
    /// How many definitions had been compiled at the statement of the first proof whose code the module has not taken
    /// up yet.
    pub(super) fn first_compiled(&self) -> Option<usize> {
        self.jobs.iter().filter_map(Weak::upgrade).filter(|owner| !owner.published.get()).map(|owner| owner.compiled).min()
    }

    fn add(&mut self, owner: &Rc<Owner>) {
        while self.jobs.front().is_some_and(|job| job.strong_count() == 0) { self.jobs.pop_front(); }
        self.jobs.push_back(Rc::downgrade(owner));
    }

    /// A prefix lookup needs the branch even when an exact lookup only
    /// wants a signature. Do this before borrowing the native name index.
    pub(super) fn nested<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>, name: Name,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() || rt.host.elab_ref().m.branch_installation(name).is_some() { return Ok(()); }
        Self::demand(rt, name, false)
    }

    /// The public view of a theorem can be just an axiom. Neither it nor
    /// a signature lookup forces the body.
    pub(super) fn demand<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>, name: Name, public: bool,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() { return Ok(()); }
        let m = &rt.host.elab_ref().m;
        if !m.env().has_pending_theorems() { return Ok(()); }
        let (name, index) = match m.branch_installation(name) {
            Some(i) if m.env().pending_theorem(i as usize).is_some() && (!public || m.has_exposed_body(name)) => (name, i as usize),
            None if let Some(parent) = m.proof_parent(name) => parent,
            _ => return Ok(()),
        };
        let interrupted = rt.host.proofs.jobs.iter().filter_map(Weak::upgrade)
            .find(|j| j.index == index && j.name == name).is_some_and(|job| job.proof.needs_owner());
        if interrupted { Self::resume(rt)?; }
        Ok(())
    }

    /// A later command can switch environments or roll back a header at
    /// any time. It can demand checked declarations, never the publication
    /// of earlier commands' records, diagnostics and compiler work.
    pub(super) fn submit_prefix<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() || !rt.host.elab_ref().m.env().has_pending_theorems() { return Ok(()); }
        let rt = (rt as &mut dyn std::any::Any).downcast_mut::<Runtime>().expect("a native proof pool");
        Self::advance(rt, Demand::Kernel).map_err(Trap)
    }

    /// Interruption retires the pool. Finish the bodies on their original
    /// branches in source order before allowing another owner effect.
    pub(super) fn resume<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() { return Ok(()); }
        let rt = (rt as &mut dyn std::any::Any).downcast_mut::<Runtime>().expect("a native proof pool");
        Self::advance(rt, Demand::Effects).map_err(Trap)
    }

    /// Send the declarations after the last job that the caller's environment has.
    fn submit_queued(rt: &mut Runtime) -> Result<()> {
        if rt.host.proofs.queued.is_empty() { return Ok(()); }
        let queued = rt.host.proofs.queued.clone();
        let m = &mut rt.elab().m;
        m.select_kernel_branch();
        if m.kernel.is_none() { return Ok(()); }
        let header: Vec<_> = queued.into_iter().filter_map(|n| m.branch_installation(n)).map(|i| m.env.at(&m.st, i as usize)).collect();
        let kernel = m.kernel.as_mut().expect("a kernel");
        // Submitting them again would take back what the running proof had the kernel decide.
        if kernel.has_checked(&m.st, &m.env, &header) { return Ok(()); }
        kernel.submit_proof(&mut m.st, &m.env, &header, &[], &[])
    }

    fn advance(rt: &mut Runtime, demand: Demand) -> Result<()> {
        let submit = matches!(demand, Demand::Kernel);
        let before = rt.host.proofs.running.unwrap_or(usize::MAX);
        let jobs: Vec<_> = rt.host.proofs.jobs.iter().filter_map(Weak::upgrade)
            .take_while(|job| job.index < before).collect();
        for job in jobs {
            // A kernel operation observes only the selected installations.
            // Initialized cells are shared across scopes, so a write must
            // also wait for proofs absent from the caller's environment.
            if submit {
                let m = &rt.elab().m;
                if m.branch_installation(job.name) != Some(job.index as u32)
                    || m.env.pending_theorem(job.index).is_none() { continue; }
            }
            if job.proof.needs_owner() { job.resolve(rt)?; }
            if submit { job.submit(rt.elab())?; }
        }
        if submit && rt.host.proofs.running.is_none() { Self::submit_queued(rt)?; }
        Ok(())
    }
}

impl Output {
    fn take_proof(&mut self) -> Option<crate::env::ProofValue> {
        let value = self.value.take()?;
        let declarations = &self.effects.declarations;
        let nested = (!declarations.entries.is_empty() || !declarations.records.is_empty()
            || !declarations.realizations.constants.is_empty()).then(|| Arc::clone(declarations));
        Some(crate::env::ProofValue { value, nested })
    }

    fn capture(e: &mut Elab<Native>, info_epoch: usize, main: usize, uses_before: (usize, usize)) -> Result<(Self, env::reader::Roots)> {
        e.freeze_diagnostics();
        let mut roots = env::reader::Roots::default();
        let effects = Effects::capture(e, main, &mut roots, uses_before)?;
        // The header's diagnostics stay with its owner. Only tasks
        // spawned in the proof are inserted into the command's log.
        let messages = LogRoots::proof_output(&e.messages, &mut roots)?;
        let (trees, holes) = (std::mem::take(&mut e.info.trees), std::mem::take(&mut e.info.assignment));
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        // A binder in the header and its uses in the body have one Lean
        // variable id. The two halves convert in the same command epoch.
        let trees = info::convert_keeping(&mut layer.rt, &trees, &holes, None, info_epoch).map_err(|Trap(t)| t)?;
        let trees = trees.iter().map(|t| roots.add(t.0.borrow().erase())).collect();
        Ok((Self { value: None, goals_accomplished: false, trees, messages, effects, seconds: 0.0, seen: Vec::new() }, roots))
    }
}

impl Pending {
    pub(crate) fn ready(&mut self) -> bool {
        self.owner.reply.borrow().as_ref().is_none_or(|r| r.proof.ready())
    }

    pub(in crate::elab) fn before_attributes<C: Core>(self, e: &mut Elab<C>) -> Result<Self> {
        let e = (e as &mut dyn std::any::Any).downcast_mut::<Elab<Native>>().expect("native proof owner");
        let report = self.publish(e, None)?;
        if let Some(kernel) = &mut e.m.kernel {
            kernel.order_proof(&e.m.env, self.index, &report.finished.published.constants);
        }
        Ok(Self { installed: Some(Box::new(report)), ..self })
    }

    /// When the command is still live its linter will capture the new
    /// entries. Otherwise update the command's frozen view as well.
    fn publish(&self, e: &mut Elab<Native>, lint: Option<&mut PendingCommandLint>) -> Result<Report> {
        let owner = &*self.owner;
        let reply = owner.reply.take();
        if let Some(why) = reply.as_ref().and_then(|r| r.proof.with(|r| r.as_ref().err().filter(|why| why.starts_with(proof_child::ALTERS)).cloned())) {
            proof_child::again_in_place(e.m.st_ref().names.display(owner.name).to_string(), &why);
        }
        // The proof's value goes to its readers first, or its owner runs it.
        let packet = match reply {
            Some(reply) if !owner.proof.needs_owner() => reply.proof.take().ok().map(|packet| (packet, Arc::clone(&reply.log))),
            Some(reply) => {
                if proof_child::every() && let Err(why) = reply.proof.take() {
                    eprintln!("{} came back: {why}", e.m.st_ref().names.display(owner.name));
                }
                None
            }
            None => None,
        };
        let (output, values, log) = match packet {
            Some(((output, observed), log)) => {
                let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
                if layer.rt.shared_ref_state().is_some_and(|(cells, _)| cells.written_since(&output.seen, owner.forked, true)) {
                    proof_child::again_in_place(layer.rt.elab().m.st_ref().names.display(owner.name).to_string(), READ_STALE);
                }
                owner.seen.replace(output.seen.clone());
                observed.merge(&mut layer.rt);
                proof_child::note_child(&layer.rt.elab().m.st_ref().names.display(owner.name).to_string(), output.seconds);
                (output, Vec::new(), Some(ChildLog { log, owner: Rc::clone(&self.owner), tasks_before: self.tasks_before }))
            }
            None if proof_child::in_child() => return Err("a proof before it runs in the module's process".into()),
            None => {
                let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
                // The driver publishes only the front command. Its
                // successors cannot query the kernel until this check
                // has been submitted.
                owner.resolve(&mut layer.rt)?;
                drop(layer);
                let (output, values) = owner.completed.borrow_mut().take().expect("resumed proof")?;
                (output, values, None)
            }
        };
        if output.effects.lacks_uses(e)? {
            proof_child::again_in_place(e.m.st_ref().names.display(owner.name).to_string(), LACKS_USES);
        }
        let published = numbered_apart(e, |e| output.effects.install(e, lint, self.index, owner, owner.limit, &values))?;
        owner.published.set(true);
        if let Some(layer) = Meta::<Native>::enter(e) && let Some((cells, _)) = layer.rt.shared_ref_state() { cells.set_open(layer.rt.host.proofs.any_open()); }
        let tasks = output.messages.read(&values)?.snapshot_tasks;
        let trees = output.trees.into_iter().map(|i| values[i].clone().downcast()).collect::<Result<Vec<_>>>()?;
        Ok(Report { finished: Finished { published, log }, tasks, trees, goals_accomplished: output.goals_accomplished })
    }

    /// How many of the declarations `pending` a kernel check were there at the statement: none once something in the
    /// command, such as an attribute that adds a declaration, had them checked.
    pub(crate) fn waiting_before(&self, pending: &[Name]) -> usize {
        pending.iter().take_while(|n| self.owner.header.contains(n)).count()
    }

    pub(crate) fn finish(self, e: &mut Elab<Native>, lint: &mut PendingCommandLint) -> Result<Finished> {
        let Report { finished, tasks, trees, goals_accomplished } = match self.installed {
            None => {
                let before = self.waiting_before(&e.m.kernel_pending);
                let later = e.m.kernel_pending.split_off(before);
                let result = self.publish(e, Some(lint));
                e.m.kernel_pending.extend(later);
                result?
            }
            Some(report) => *report,
        };
        lint.frame.all.extend(finished.published.constants.iter().map(|c| c.name).filter(|n| *n != self.name));
        insert_proof(lint, tasks, trees, self.tasks_before)?;
        if goals_accomplished {
            lint.frame.goals_accomplished = self.goals_accomplished;
        }
        Ok(finished)
    }
}
