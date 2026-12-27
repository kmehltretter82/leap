//! The declarations in which a module's artifact differs from an earlier one of the same module. If the two differ in
//! nothing else, every importer sees both modules alike but for these names ([`crate::asked`]).
//!
//! A declaration may be added, of any kind, with its entries in the tables that are asked by a declaration's name: nothing
//! that ran could call it or have found it. Of the declarations that were there, theorems, definitions and axioms may have
//! another type or value or be gone, and code may be another: what looks one of them up or runs it asks for its name. An
//! added declaration that does something when it is imported is refused.
use crate::artifact::{Artifact, Section};
use crate::env::{Const, Kind, Store};
use crate::name::{Name, Names};
use crate::record::{Record, Tag};
use lean_rt::obj::Ref;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fmt::Debug;
use std::path::Path;

/// The extensions in which a theorem has an entry: its name, or a pair of it and the data. The last two are for a theorem
/// that holds by `rfl`.
const THEOREM_EXTS: [&str; 6] = [
    "Lean.declRangeExt", "Lean.docStringExt", "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
    AXIOMS, "Lean.defeqAttr", "Lean.backwardDefeqAttr",
];
/// The extension of the axioms that a declaration depends on, by name. Lean code that gets its state gets all of them, but for
/// Lean's own `collectAxioms` ([`crate::asked::by_name`]).
pub(crate) const AXIOMS: &str = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";
/// The extension in which a module lists the modules it uses. Only tools that check imports read it.
pub(crate) const MODULE_USES: &str = "_private.Lean.ExtraModUses.0.Lean.extraModUses";
/// The extension of a module's documentation, whose entries hold their places in the source file.
pub(crate) const MODULE_DOCS: &str = "_private.Lean.DocString.Extension.0.Lean.moduleDocExt";
const RANGES: &str = "Lean.declRangeExt";
/// The extension of the namespaces, by name. Lean code that gets its state gets all of them, but for the lookup of one
/// ([`crate::asked::by_name`]).
pub(crate) const NAMESPACES: &str = "_private.Lean.Namespace.0.Lean.namespacesExt";
/// Extensions of the compiler that hold the code of declarations and what follows from it, under the name of the code.
const CODE: [&str; 6] = ["Lean.IR.declMapExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.impureSigExt",
    "Lean.Compiler.LCNF.specExtension", "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"];
/// The extension of the matchers, by name. Lean code that gets its state gets all of them, but for the lookup of one
/// ([`crate::asked::by_name`]).
pub(crate) const MATCHERS: &str = "Lean.Meta.Match.Extension.extension";
/// The extensions of the functions defined by recursion, by name.
const RECURSION: [&str; 3] = ["Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.PartialFixpoint.eqnInfoExt"];
/// Extensions by whose entries a declaration does something in every importer.
const EFFECTS: [&str; 3] = ["Lean.regularInitAttr", "Lean.builtinInitAttr", "Lean.exportAttr"];

/// Whether the entries of extension `ext` are those of declarations or namespaces and are only asked for by their names, unless Lean
/// code gets them whole.
pub(crate) fn is_by_name(ext: &str) -> bool {
    matches!(ext, NAMESPACES | MATCHERS) || ext != MODULE_USES && ext != MODULE_DOCS && (THEOREM_EXTS.contains(&ext) || crate::elab::lean_meta::ignores_imported_entries(ext))
}

/// The declarations in which two artifacts differ.
pub(crate) struct Changes {
    pub(crate) names: Names,
    /// Those that only the new one has, with the names of their code and new namespaces.
    pub(crate) added: Vec<Name>,
    /// The declarations that both have, with another type or value, or other code, and those that only the old one has.
    pub(crate) changed: Vec<Name>,
    /// The theorems that both have, with another proof and nothing else, each with what stands for the old proof in a record of
    /// what a module asked for ([`crate::asked::proof_id`]).
    pub(crate) proofs: Vec<(Name, u64)>,
    /// A declaration that both have, or a part of the module's documentation, lies elsewhere in the source file.
    pub(crate) moved: bool,
    /// The modules that it uses are listed otherwise.
    pub(crate) uses: bool,
    /// The extensions whose entries differ.
    pub(crate) tables: BTreeSet<String>,
}

/// Whether two values of one store are the same: their terms and names are interned, so that equal ones have equal
/// numbers.
fn same(a: &impl Debug, b: &impl Debug) -> bool { format!("{a:?}") == format!("{b:?}") }

fn elements(array: Ref<'static>) -> impl Iterator<Item = Ref<'static>> { (0..array.array_size()).map(move |i| array.array_get(i)) }

/// The declaration that an entry of a table by name is of: the entry, the first field of it, or that field's.
fn key(entry: Ref<'static>) -> Option<Ref<'static, lean_rt::views::Name>> {
    let mut at = entry;
    for _ in 0..3 {
        if at.is_scalar() { return None; }
        if let Ok(name) = at.downcast::<lean_rt::views::Name>() { return Some(name); }
        if at.num_objs() == 0 { return None; }
        at = at.field(0);
    }
    None
}

/// `name` as one of `names`.
fn intern(names: &mut Names, name: Ref<'static, lean_rt::views::Name>) -> Name {
    lean_rt::name::name_components(name).into_iter().fold(Name::ANON, |at, part| match part {
        lean_rt::name::Comp::Str(s) => names.str(at, s),
        lean_rt::name::Comp::Num(k) => names.num(at, k),
    })
}

/// The entries that `tables` has for extension `ext`.
fn table(tables: &Tables, ext: &str) -> Option<Ref<'static>> { tables.iter().find(|(e, _)| e == ext).map(|e| e.1) }

/// The entries of a table with the names of their declarations.
fn keyed(names: &mut Names, entries: Option<Ref<'static>>) -> Vec<(Option<Name>, Ref<'static>)> {
    entries.into_iter().flat_map(elements).map(|e| (key(e).map(|name| intern(names, name)), e)).collect()
}

/// The entries of the table of extension `ext` by the names of their declarations. A table that has an entry without one, or
/// two of a name, is not by name after all.
fn by_name(names: &mut Names, ext: &str, entries: Option<Ref<'static>>) -> Result<FxHashMap<Name, Ref<'static>>, String> {
    let mut found = FxHashMap::default();
    for (name, entry) in keyed(names, entries) {
        let name = name.ok_or_else(|| format!("an entry without a name of {ext}"))?;
        if found.insert(name, entry).is_some() { return Err(format!("two entries of a name of {ext}")); }
    }
    Ok(found)
}

/// The declaration that a record is of, for the records that are only asked for by a declaration's name.
fn record_name(r: &Record) -> Option<Name> {
    match r {
        Record::Tag(_, name) | Record::Reducibility { name, scope: None, .. } | Record::Class { name, .. } | Record::Structure { name, .. }
        | Record::AuxParentProjection { name, .. } | Record::Projection { name, .. } | Record::NoConfusion { name, .. }
        | Record::SparseCasesOn { name, .. } | Record::Matcher { name, .. } | Record::CongrKinds { name, .. } | Record::FunIndInfo { name, .. }
        | Record::StructuralRec { name, .. } | Record::MethodSpecs { name, .. } | Record::DeclRanges { name, .. } => Some(*name),
        _ => None,
    }
}

/// The tables of a region of entries: each extension's, without the empty ones.
type Tables = Vec<(String, Ref<'static>)>;

fn tables(array: Ref<'static>) -> Tables {
    elements(array).map(|e| (crate::name::lean_module_text(e.field(0).downcast().expect("an extension's name")), e.field(1)))
        .filter(|(_, entries)| entries.array_size() != 0).collect()
}

/// The entries of an artifact, by section and by the level that an importer sees.
fn entries(a: &Artifact) -> Result<Vec<Tables>, String> {
    let mut out = Vec::new();
    for section in [Section::Ir, Section::Entries, Section::ColdEntries] {
        let root = if a.has_section(section) {
            let (offset, len, hash) = a.place(section)?;
            Some(lean_rt::region::map_section(&a.path, &a.file, offset, len, &hash).map_err(|e| format!("{e:?}"))?.root())
        } else { None };
        if section == Section::Ir { out.push(root.map(tables).unwrap_or_default()); continue; }
        for level in 0..3 { out.push(root.map(|root| tables(root.field(level))).unwrap_or_default()); }
    }
    Ok(out)
}

/// Compare the artifacts `old` and `new` of a module, but for their manifests and kernel sections. An error says in what
/// else they differ.
pub(crate) fn changes(old: &Path, new: &Path) -> Result<Changes, String> {
    let open = |path: &Path| {
        let hash = crate::artifact::of_hex(&path.file_name().and_then(|f| f.to_str()).unwrap_or_default().chars().take(64).collect::<String>())?;
        let (header, _) = Artifact::header(path, &hash)?;
        Ok::<_, String>((header, Artifact::map(path, &hash)?, hash))
    };
    let ((old_header, old, old_hash), (new_header, new, _)) = (open(old)?, open(new)?);
    if old_header != new_header { return Err("header".into()); }
    let states = |a: &Artifact| if a.has_section(Section::States) { a.section(Section::States).map(<[u8]>::to_vec) } else { Ok(Vec::new()) };
    if states(&old)? != states(&new)? { return Err("extension states".into()); }

    let mut st = Store::empty();
    let mut read = |a: &Artifact| Ok::<_, String>(super::const_section::read_all(&mut st, 0, a.section(Section::Constants)?, &FxHashMap::default(), false));
    let ((old_consts, old_wf, old_structural), (new_consts, new_wf, new_structural)) = (read(&old)?, read(&new)?);
    let had: FxHashSet<Name> = old_consts.iter().map(|c| c.name).collect();
    let has: FxHashSet<Name> = new_consts.iter().map(|c| c.name).collect();
    let mut added: FxHashSet<Name> = has.difference(&had).copied().collect();
    let may_change = |c: &Const| matches!(c.kind, Kind::Thm { .. } | Kind::Def { .. } | Kind::Opaque { .. } | Kind::Axiom);
    let mut changed: FxHashSet<Name> = FxHashSet::default();
    let mut proofs: FxHashMap<Name, u64> = FxHashMap::default();
    for c in old_consts.iter().filter(|c| !has.contains(&c.name)) {
        if !may_change(c) { return Err(format!("a declaration is gone: {}", st.names.display(c.name))); }
        changed.insert(c.name);
    }
    let nodes = super::const_section::proof_nodes(old.section(Section::Constants)?);
    for ((a, node), b) in old_consts.iter().zip(nodes).filter(|(c, _)| has.contains(&c.name)).zip(new_consts.iter().filter(|c| had.contains(&c.name))) {
        if same(a, b) { continue; }
        if a.name != b.name || !may_change(a) || !may_change(b) { return Err(format!("declarations, first {}", st.names.display(a.name))); }
        if let (Kind::Thm { all: a_all, .. }, Kind::Thm { all: b_all, .. }) = (&a.kind, &b.kind)
            && a.ty == b.ty && a.lparams == b.lparams && a.unsafe_ == b.unsafe_ && a_all == b_all {
            proofs.insert(a.name, crate::asked::proof_id(&old_hash, node.expect("a theorem's proof")));
        } else { changed.insert(a.name); }
    }
    // A function defined by recursion can be the same term as before with another body as it was written, which is asked for by its name.
    let shown = |n: &Name| [format!("{:?} {:?}", old_wf.get(n), old_structural.get(n)), format!("{:?} {:?}", new_wf.get(n), new_structural.get(n))];
    let recursive: FxHashSet<Name> = old_wf.keys().chain(old_structural.keys()).chain(new_wf.keys()).chain(new_structural.keys()).copied().collect();
    changed.extend(recursive.into_iter().filter(|n| !added.contains(n) && { let [a, b] = shown(n); a != b }));

    let mut names = st.names;
    let (old_entries, new_entries) = (entries(&old)?, entries(&new)?);
    let mut equal = FxHashSet::default();
    let mut same_data = |a: Ref<'static>, b: Ref<'static>| a.same_plain_data(b, &mut equal);
    // The code of a declaration has names of its own too, which no constant has.
    for (old, new) in old_entries.iter().zip(&new_entries) {
        for ext in CODE {
            let (old, new) = (table(old, ext), table(new, ext));
            if old.zip(new).is_some_and(|(a, b)| same_data(a, b)) { continue; }
            let (old, new) = (by_name(&mut names, ext, old)?, by_name(&mut names, ext, new)?);
            for &name in old.keys().filter(|name| !new.contains_key(name)).chain(new.keys()) {
                if old.get(&name).zip(new.get(&name)).is_some_and(|(a, b)| same_data(*a, *b)) { continue; }
                if !old.contains_key(&name) && !had.contains(&name) { added.insert(name); } else if !added.contains(&name) { changed.insert(name); }
            }
        }
    }

    let old_records = crate::record_bin::decode(&mut names, old.section(Section::Records)?)?;
    let new_records = crate::record_bin::decode(&mut names, new.section(Section::Records)?)?;
    // Every importer reads how many universe parameters each instance has.
    let instances: FxHashSet<Name> = new_records.iter().filter_map(|r| if let Record::Instance { name, .. } = r { Some(*name) } else { None }).collect();
    let params = |consts: &[Const]| consts.iter().filter(|c| changed.contains(&c.name) && instances.contains(&c.name)).map(|c| (c.name, c.lparams.len())).collect::<FxHashMap<_, _>>();
    if params(&old_consts) != params(&new_consts) { return Err("an instance's universe parameters".into()); }
    // A namespace that a module opens is asked for by its name.
    let namespaces = |records: &[Record]| records.iter().filter_map(|r| if let Record::Tag(Tag::Namespace, n) = r { Some(*n) } else { None }).collect::<FxHashSet<Name>>();
    let (old_namespaces, new_namespaces) = (namespaces(&old_records), namespaces(&new_records));
    for &n in old_namespaces.symmetric_difference(&new_namespaces) {
        if had.contains(&n) || old_records.iter().any(|r| record_name(r) == Some(n)) { changed.insert(n); } else { added.insert(n); }
    }
    // A theorem whose proof alone is another, unless a table by name says something else of it: that it holds by `rfl`, or its axioms.
    let tags = |records: &[Record]| records.iter().filter_map(|r| if let Record::Tag(t @ (Tag::Defeq | Tag::BackwardDefeq), n) = r { Some((*n, *t as u8)) } else { None }).collect::<FxHashSet<_>>();
    changed.extend(tags(&old_records).symmetric_difference(&tags(&new_records)).map(|(n, _)| *n).filter(|n| proofs.contains_key(n)));
    for (old, new) in old_entries.iter().zip(&new_entries) {
        for ext in THEOREM_EXTS.iter().filter(|ext| **ext != RANGES) {
            let (old, new) = (table(old, ext), table(new, ext));
            if proofs.is_empty() && *ext != AXIOMS || old.zip(new).is_some_and(|(a, b)| same_data(a, b)) { continue; }
            let (old, new) = (by_name(&mut names, ext, old)?, by_name(&mut names, ext, new)?);
            // Another declaration's axioms can change without it, with what it uses.
            if *ext == AXIOMS {
                let differ = old.iter().filter(|(n, a)| new.get(n).is_some_and(|b| !same_data(**a, *b))).map(|(n, _)| *n).filter(|n| !added.contains(n)).collect::<Vec<_>>();
                changed.extend(differ);
            }
            changed.extend(proofs.keys().filter(|n| match (old.get(n), new.get(n)) { (Some(a), Some(b)) => !same_data(*a, *b), (a, b) => a.is_some() != b.is_some() }));
        }
    }
    proofs.retain(|n, _| !changed.contains(n));
    let uses = |records: &[Record]| records.iter().filter(|r| r.module_use().is_some()).cloned().collect::<Vec<_>>();
    let mut other_uses = uses(&old_records) != uses(&new_records);
    let mut moved = false;
    let other = |records: Vec<Record>| records.into_iter().filter(|r| r.module_use().is_none() && !record_name(r).is_some_and(|n| added.contains(&n)
        || changed.contains(&n) && matches!(r, Record::DeclRanges { .. } | Record::Matcher { .. } | Record::Tag(Tag::Defeq | Tag::BackwardDefeq | Tag::Namespace, _)))).collect::<Vec<_>>();
    let (old_records, new_records) = (other(old_records), other(new_records));
    if old_records.len() != new_records.len() {
        let kinds = |of: &[Record], other: &[Record]| {
            let other: FxHashSet<String> = other.iter().map(|r| format!("{r:?}")).collect();
            of.iter().map(|r| (r, format!("{r:?}"))).filter(|(_, shown)| !other.contains(shown)).map(|(r, shown)| {
                let kind = shown.split([' ', '{', ',']).next().unwrap_or_default().to_owned();
                match r { Record::DeclRanges { .. } => kind, _ => record_name(r).map_or(kind.clone(), |n| format!("{kind} {}", names.display(n))) }
            }).collect::<BTreeSet<_>>()
        };
        return Err(format!("records, gone {:?}, new {:?}", kinds(&old_records, &new_records), kinds(&new_records, &old_records)));
    }
    for (a, b) in old_records.iter().zip(&new_records) {
        match (a, b) {
            (a, b) if a == b => {}
            (Record::DeclRanges { name: a, .. }, Record::DeclRanges { name: b, .. }) if a == b => moved = true,
            (a, _) => return Err(format!("records, {}", format!("{a:?}").split([' ', '{']).next().unwrap_or_default())),
        }
    }

    let module = |a: &Artifact| serde_json::from_slice::<serde_json::Map<String, Value>>(a.section(Section::Module)?).map_err(|e| e.to_string());
    let (old_module, new_module) = (module(&old)?, module(&new)?);
    let other_names: FxHashSet<String> = added.iter().chain(&changed).map(|&n| crate::record::name_json(&names, n).to_string()).collect();
    // Whether a list has the same elements, in one order, but for those of declarations that differ.
    let same_list = |a: Option<&Value>, b: Option<&Value>| {
        let left = |v: Option<&Value>| v.and_then(Value::as_array).into_iter().flatten().filter(|n| !other_names.contains(&n.to_string())).cloned().collect::<Vec<_>>();
        left(a) == left(b)
    };
    // The printed names of the module's code, in the order of the table that has it, which is compared below.
    for (module, entries) in [(&old_module, &old_entries), (&new_module, &new_entries)] {
        let printed: Vec<Value> = table(&entries[0], CODE[0]).into_iter().flat_map(elements).filter_map(key).map(|name| Value::String(lean_rt::name::to_string(name))).collect();
        if module.get("ir_decls").and_then(Value::as_array).map_or(&[][..], Vec::as_slice) != printed { return Err("the list of the module's code".into()); }
    }
    for field in old_module.keys().chain(new_module.keys()).collect::<BTreeSet<_>>() {
        // Digests and summaries of what is compared here.
        if field == "self_digests" || field == "ir_decls" || field.ends_with("_exts") || field.ends_with("_immutable") { continue; }
        let (a, b) = (old_module.get(field), new_module.get(field));
        let equal = a == b || match field.as_str() {
            "visibility" => match (a.and_then(Value::as_object), b.and_then(Value::as_object)) {
                (Some(a), Some(b)) => a.keys().eq(b.keys()) && a.iter().all(|(k, v)| v == &b[k] || matches!(k.as_str(), "absent" | "axioms") && same_list(Some(v), b.get(k))),
                _ => false,
            },
            "partial_axioms" => same_list(a, b),
            // Groups of declarations that recurse into each other, which are asked for by the name of one.
            "recursion" => {
                let left = |v: Option<&Value>| v.and_then(Value::as_array).into_iter().flatten().filter(|group| {
                    let names = group.get("structural").or(group.get("wf")).and_then(Value::as_array);
                    !names.is_some_and(|names| names.iter().all(|n| other_names.contains(&n.to_string())))
                }).cloned().collect::<Vec<_>>();
                left(a) == left(b)
            }
            _ => false,
        };
        if !equal { return Err(format!("the module's {field}")); }
    }

    let mut differing = BTreeSet::new();
    for (old, new) in old_entries.iter().zip(&new_entries) {
        let order = |t: &Tables| t.iter().map(|(ext, _)| ext.clone()).filter(|ext| !is_by_name(ext) && ext != MODULE_USES && ext != MODULE_DOCS).collect::<Vec<_>>();
        if order(old) != order(new) { return Err("the extensions with entries".into()); }
        for ext in old.iter().chain(new).map(|(ext, _)| ext.as_str()).collect::<BTreeSet<_>>() {
            let (a, b) = (table(old, ext), table(new, ext));
            if let (Some(a), Some(b)) = (a, b) && same_data(a, b) { continue; }
            differing.insert(ext.to_owned());
            if ext == MODULE_USES { other_uses = true; continue; }
            if ext == MODULE_DOCS {
                // An entry is the text and its place.
                let texts = |t: Option<Ref<'static>>| t.into_iter().flat_map(elements).map(|e| e.field(0)).collect::<Vec<_>>();
                let (a, b) = (texts(a), texts(b));
                if a.len() != b.len() || !a.iter().zip(&b).all(|(&a, &b)| same_data(a, b)) { return Err("the module's documentation".into()); }
                moved = true;
                continue;
            }
            if !is_by_name(ext) { return Err(format!("entries of {ext}")); }
            by_name(&mut names, ext, a)?;
            by_name(&mut names, ext, b)?;
            let (a, b) = (keyed(&mut names, a), keyed(&mut names, b));
            if EFFECTS.contains(&ext) && b.iter().any(|(name, _)| name.is_some_and(|n| added.contains(&n))) {
                return Err(format!("an added declaration that acts on import: {ext}"));
            }
            let may_change = ext == MATCHERS || RECURSION.contains(&ext) || THEOREM_EXTS.contains(&ext) || CODE.contains(&ext);
            let left = |t: Vec<(Option<Name>, Ref<'static>)>| t.into_iter().filter(|(name, _)| !name.is_some_and(|n| added.contains(&n) || may_change && changed.contains(&n)))
                .map(|(_, e)| e).collect::<Vec<_>>();
            let (a, b) = (left(a), left(b));
            if a.len() != b.len() { return Err(format!("entries of {ext}")); }
            for (x, y) in a.iter().zip(&b) {
                if same_data(*x, *y) { continue; }
                if ext == RANGES && same_data(x.field(0), y.field(0)) { moved = true; continue; }
                return Err(format!("entries of {ext}"));
            }
        }
    }
    let sorted = |of: FxHashSet<Name>| { let mut of: Vec<Name> = of.into_iter().collect(); of.sort_unstable_by_key(|n| n.0); of };
    let mut proofs: Vec<(Name, u64)> = proofs.into_iter().collect();
    proofs.sort_unstable_by_key(|(n, _)| n.0);
    Ok(Changes { added: sorted(added), changed: sorted(changed), proofs, names, moved, uses: other_uses, tables: differing })
}

/// `artifact-changes`: for each line `OLD NEW` of the input, two artifacts of a module, a line of JSON: the declarations
/// that were added, and those that changed or are gone, each with Lean's hashes of its name and of the name's
/// parts, and the theorems with another proof alone, or what else differs.
pub(crate) fn command() {
    let pairs: Vec<String> = std::io::stdin().lines().map(|l| l.expect("a line")).collect();
    for pair in pairs {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let line = match changes(Path::new(old), Path::new(new)) {
            Ok(c) => {
                let hashes = |mut n: Name| {
                    let mut out = Vec::new();
                    while !n.is_anon() { out.push(c.names.lean_hash(n)); n = c.names.prefix(n); }
                    out
                };
                let shown = |of: &[Name]| of.iter().map(|&n| (c.names.display(n), hashes(n))).collect::<Vec<_>>();
                serde_json::json!({"moved": c.moved, "uses": c.uses, "tables": c.tables, "added": shown(&c.added), "changed": shown(&c.changed),
                    "proofs": c.proofs.iter().map(|(n, id)| (c.names.display(*n), id)).collect::<Vec<_>>()})
            }
            Err(e) => serde_json::json!({"differs": e}),
        };
        println!("{line}");
    }
}
