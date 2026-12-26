//! What a module's artifact has that an earlier one of the same module had not, where the two differ only in added
//! theorems. Every importer sees both modules alike, but for the new names ([`crate::asked`]).
use crate::artifact::{Artifact, Section};
use crate::env::{Const, Kind, Store};
use crate::name::{Name, Names};
use crate::record::{Record, Tag};
use lean_rt::obj::Ref;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::fmt::Debug;
use std::path::Path;

/// The extensions in which a theorem without attributes has an entry of its own: its name, or a pair of it and the data.
/// The last two are for a theorem that holds by `rfl`.
pub(crate) const THEOREM_EXTS: [&str; 6] = [
    "Lean.declRangeExt", "Lean.docStringExt", "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
    "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt", "Lean.defeqAttr", "Lean.backwardDefeqAttr",
];

/// The extension in which a module lists the modules it uses. Only tools that check imports read it.
pub(crate) const MODULE_USES: &str = "_private.Lean.ExtraModUses.0.Lean.extraModUses";

/// The theorems that `new` has and `old` has not.
pub(crate) struct Added {
    pub(crate) names: Names,
    pub(crate) theorems: Vec<Name>,
    /// A declaration that both have lies elsewhere in the source file.
    pub(crate) moved: bool,
    /// The modules that it uses are listed otherwise.
    pub(crate) uses: bool,
}

/// Whether two values of one store are the same: their terms and names are interned, so that equal ones have equal
/// numbers.
fn same(a: &impl Debug, b: &impl Debug) -> bool { format!("{a:?}") == format!("{b:?}") }

fn elements(array: Ref<'static>) -> impl Iterator<Item = Ref<'static>> { (0..array.array_size()).map(move |i| array.array_get(i)) }

/// Compare the artifacts `old` and `new` of a module, but for their manifests and kernel sections. An error says in what
/// they differ besides added theorems.
pub(crate) fn theorems(old: &Path, new: &Path) -> Result<Added, String> {
    let open = |path: &Path| {
        let hash = crate::artifact::of_hex(&path.file_name().and_then(|f| f.to_str()).unwrap_or_default().chars().take(64).collect::<String>())?;
        let (header, _) = Artifact::header(path, &hash)?;
        Ok::<_, String>((header, Artifact::map(path, &hash)?))
    };
    let ((old_header, old), (new_header, new)) = (open(old)?, open(new)?);
    if old_header != new_header { return Err("header".into()); }
    let bytes = |a: &Artifact, s: Section| if a.has_section(s) { a.section(s).map(<[u8]>::to_vec) } else { Ok(Vec::new()) };
    let equal = |s: Section| Ok::<_, String>(bytes(&old, s)? == bytes(&new, s)?);
    for (what, s) in [("compiled code", Section::Ir), ("extension states", Section::States)] {
        if !equal(s)? { return Err(what.into()); }
    }

    let mut st = Store::empty();
    let mut read = |a: &Artifact| Ok::<_, String>(super::const_section::read_all(&mut st, 0, a.section(Section::Constants)?, &FxHashMap::default(), false));
    let ((old_consts, old_wf, old_structural), (new_consts, new_wf, new_structural)) = (read(&old)?, read(&new)?);
    let had: FxHashSet<Name> = old_consts.iter().map(|c| c.name).collect();
    let (kept, theorems): (Vec<&Const>, Vec<&Const>) = new_consts.iter().partition(|c| had.contains(&c.name));
    if let Some(c) = theorems.iter().find(|c| !matches!(c.kind, Kind::Thm { .. })) {
        return Err(format!("an added declaration that is no theorem: {}", st.names.display(c.name)));
    }
    if kept.len() != old_consts.len() { return Err("a declaration is gone".into()); }
    if let Some((a, _)) = old_consts.iter().zip(&kept).find(|(a, b)| !same(a, b)) {
        return Err(format!("declarations, first {}", st.names.display(a.name)));
    }
    let same_map = |a: &FxHashMap<Name, String>, b: &FxHashMap<Name, String>| a == b;
    let shown = |m: Vec<(Name, String)>| m.into_iter().collect::<FxHashMap<_, _>>();
    if !same_map(&shown(old_wf.iter().map(|(&n, i)| (n, format!("{i:?}"))).collect()), &shown(new_wf.iter().map(|(&n, i)| (n, format!("{i:?}"))).collect()))
        || !same_map(&shown(old_structural.iter().map(|(&n, i)| (n, format!("{i:?}"))).collect()), &shown(new_structural.iter().map(|(&n, i)| (n, format!("{i:?}"))).collect())) {
        return Err("recursion".into());
    }
    let theorems: Vec<Name> = theorems.iter().map(|c| c.name).collect();
    let added: FxHashSet<Name> = theorems.iter().copied().collect();
    let mut moved = false;

    let mut names = st.names;
    let old_records = crate::record_bin::decode(&mut names, old.section(Section::Records)?)?;
    let new_records = crate::record_bin::decode(&mut names, new.section(Section::Records)?)?;
    let uses = |records: &[Record]| records.iter().filter(|r| r.module_use().is_some()).cloned().collect::<Vec<_>>();
    let mut other_uses = uses(&old_records) != uses(&new_records);
    let old_records: Vec<Record> = old_records.into_iter().filter(|r| r.module_use().is_none()).collect();
    let kept: Vec<&Record> = new_records.iter()
        .filter(|r| r.module_use().is_none()
            && !matches!(r, Record::DeclRanges { name, .. } | Record::Tag(Tag::Defeq | Tag::BackwardDefeq, name) if added.contains(name))).collect();
    let differ = |r: &Record| format!("records, {}", format!("{r:?}").split([' ', '(', '{']).next().unwrap_or_default());
    for i in 0..old_records.len().max(kept.len()) {
        match (old_records.get(i), kept.get(i)) {
            (Some(a), Some(&b)) if a == b => {}
            (Some(Record::DeclRanges { name: a, .. }), Some(Record::DeclRanges { name: b, .. })) if a == b => moved = true,
            (a, b) => return Err(differ(a.or(b.copied()).expect("a record"))),
        }
    }

    let module = |a: &Artifact| serde_json::from_slice::<serde_json::Map<String, Value>>(a.section(Section::Module)?).map_err(|e| e.to_string());
    let (old_module, new_module) = (module(&old)?, module(&new)?);
    let json: FxHashSet<String> = theorems.iter().map(|&n| crate::record::name_json(&names, n).to_string()).collect();
    for key in old_module.keys().chain(new_module.keys()).collect::<std::collections::BTreeSet<_>>() {
        // The digests are of what is compared here, the list of extensions of what follows.
        if matches!(key.as_str(), "self_digests" | "cold_entries_exts") { continue; }
        let (a, b) = (old_module.get(key), new_module.get(key));
        if a == b { continue; }
        // The forms in which declarations are exported, by name: an added theorem has one.
        let forms = key == "visibility" && match (a.and_then(Value::as_object), b.and_then(Value::as_object)) {
            (Some(a), Some(b)) => a.len() == b.len() && a.iter().all(|(k, old)| b.get(k).is_some_and(|new| match (old.as_array(), new.as_array()) {
                (Some(old), Some(new)) if k == "absent" || k == "axioms" => old.iter().eq(new.iter().filter(|n| !json.contains(&n.to_string()))),
                _ => old == new,
            })),
            _ => false,
        };
        if !forms { return Err(format!("the module's {key}")); }
    }

    for section in [Section::Entries, Section::ColdEntries] {
        if equal(section)? { continue; }
        let region = |a: &Artifact| {
            if !a.has_section(section) { return Ok(None); }
            let (offset, len, hash) = a.place(section)?;
            lean_rt::region::map_section(&a.path, &a.file, offset, len, &hash).map(Some).map_err(|e| format!("{e:?}"))
        };
        let (a, b) = (region(&old)?, region(&new)?);
        for level in 0..3 {
            let tables = |r: &Option<lean_rt::region::Region>| -> Vec<(String, Ref<'static>)> {
                let Some(r) = r else { return Vec::new() };
                elements(r.root().field(level)).map(|e| (crate::name::lean_module_text(e.field(0).downcast().expect("an extension's name")), e.field(1)))
                    .filter(|(_, entries)| entries.array_size() != 0).collect()
            };
            let (mut old, mut new) = (tables(&a), tables(&b));
            let mut take_uses = |t: &mut Vec<(String, Ref<'static>)>| t.iter().position(|(n, _)| n == MODULE_USES).map(|i| t.remove(i).1);
            other_uses |= match (take_uses(&mut old), take_uses(&mut new)) {
                (Some(a), Some(b)) => !a.structurally_equal(b),
                (None, None) => false,
                _ => true,
            };
            let order = |t: &[(String, Ref<'static>)]| t.iter().map(|(n, _)| n.clone()).filter(|n| !THEOREM_EXTS.contains(&n.as_str())).collect::<Vec<_>>();
            if order(&old) != order(&new) { return Err("the extensions with entries".into()); }
            for (ext, after) in &new {
                let before = old.iter().find(|(n, _)| n == ext).map(|(_, es)| elements(*es).collect::<Vec<_>>()).unwrap_or_default();
                let is_new = |e: &Ref<'static>| THEOREM_EXTS.contains(&ext.as_str())
                    && e.downcast::<lean_rt::views::Name>().or_else(|_| e.field(0).downcast()).is_ok_and(|n| added.iter().any(|&t| names.lean_hash(t) == lean_rt::name::hash(n)));
                let after: Vec<_> = elements(*after).filter(|e| !is_new(e)).collect();
                if before.len() != after.len() { return Err(format!("entries of {ext}")); }
                for (x, y) in before.iter().zip(&after) {
                    if x.structurally_equal(*y) { continue; }
                    if ext == "Lean.declRangeExt" && x.field(0).structurally_equal(y.field(0)) { moved = true; continue; }
                    return Err(format!("entries of {ext}"));
                }
            }
            if let Some((ext, _)) = old.iter().find(|(n, _)| !new.iter().any(|(m, _)| m == n)) { return Err(format!("entries of {ext}")); }
        }
    }
    Ok(Added { names, theorems, moved, uses: other_uses })
}

/// `added-theorems`: for each line `OLD NEW` of the input, two artifacts of a module, a line of JSON: the theorems that
/// were added, each with Lean's hashes of its name and of the name's parts, or what else differs.
pub(crate) fn command() {
    let pairs: Vec<String> = std::io::stdin().lines().map(|l| l.expect("a line")).collect();
    for pair in pairs {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let line = match theorems(Path::new(old), Path::new(new)) {
            Ok(a) => {
                let hashes = |mut n: Name| {
                    let mut out = Vec::new();
                    while !n.is_anon() { out.push(a.names.lean_hash(n)); n = a.names.prefix(n); }
                    out
                };
                serde_json::json!({"moved": a.moved, "uses": a.uses, "theorems": a.theorems.iter().map(|&n| (a.names.display(n), hashes(n))).collect::<Vec<_>>()})
            }
            Err(e) => serde_json::json!({"differs": e}),
        };
        println!("{line}");
    }
}
