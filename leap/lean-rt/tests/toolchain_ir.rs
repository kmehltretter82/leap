//! Check the host's calling conventions and constructor layouts against the pinned toolchain's IR.
//! Reading these files needs neither a compiled LeapMeta module nor an executable compiler.
#![forbid(unsafe_code)]
use lean_rt::{calls::CALLS, images::Images, ir, name, obj::{Obj, Ref}, views::Name};
use std::{collections::BTreeMap, path::PathBuf};

#[test]
fn call_table_matches_source_order() {
    let source = include_str!("../src/calls.list").lines()
        .filter_map(|line| line.split_whitespace().next());
    assert!(source.eq(CALLS.iter().map(|(name, _)| *name)));
}

// The decoder checks constructor layouts before returning the code. We discard it
// without executing or linking it, so the function IDs are immaterial.
struct Unlinked;

impl ir::Resolve for Unlinked {
    fn fun(&mut self, _: Ref<'_, Name>) -> u32 { 0 }
}

#[test]
#[ignore = "requires the trusted toolchain's lib/lean images in ELAN_HOME"]
fn core_call_signatures_and_layouts() {
    let home = std::env::var_os("ELAN_HOME").map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap()).join(".elan"));
    let dir = home.join("toolchains").join(env!("LEAN_ELAN")).join("lib/lean");
    let roots = ["Lean", "Std"].map(|s| Obj::<Name>::of_str(s).persist());
    let images = Images::imported(vec![dir], &roots, &mut |_| None).expect("load Lean and Std");
    let mut pending = BTreeMap::new();
    for (n, sig) in CALLS {
        // Several Rust stubs can name the same Lean declaration.
        if !n.starts_with("Leap.") && let Some(previous) = pending.insert(*n, sig) {
            assert_eq!(previous, sig, "conflicting call signatures for {n}");
        }
    }
    let count = pending.len();
    let mut errors = Vec::new();
    let mut bodies = 0;
    for index in 0..images.modules().len() {
        let Some(decls) = images.ir_decls(index) else { continue };
        for decl in decls.iter() {
            let head = ir::decode_head(decl);
            if head.body().is_some() {
                ir::decode_code(&head, &mut Unlinked);
                bodies += 1;
            }
            let n = name::to_string(head.name());
            if let Some(sig) = pending.remove(n.as_str())
                && let Err(e) = sig.check(&head)
            {
                errors.push(format!("{n}: {e}"));
            }
        }
    }
    errors.extend(pending.keys().map(|n| format!("{n}: missing from Lean and Std")));
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    assert!(bodies > 0, "missing IR function bodies");
    eprintln!("checked {count} calls and decoded {bodies} bodies in {} modules", images.modules().len());
}
