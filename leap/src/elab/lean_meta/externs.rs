//! The externs the meta layer implements, in one table of [`lean_rt::externs::Extern`] rows: Lean's runtime and
//! kernel functions on terms, metavariables and the environment that the engine provides. They are registered from
//! here only, as the host's functions.
#![forbid(unsafe_code)]
use super::{MetaHost, boundary, env};
use crate::core::Core;
use lean_rt::externs::{Extern, Model, t, ts};
use lean_rt::interp::{Own, Rt};

/// The meta layer's externs, by Lean constant.
pub fn table<C: Core>() -> Vec<Extern<MetaHost<C>>> {
    use Model::*;
    vec![
        ts("lean_expr_abstract", Inner, boundary::abstract_::<C>()),
        ts("lean_expr_abstract_range", Inner, boundary::abstract_range::<C>()),
        ts("lean_expr_data", Definition, boundary::e_data::<C>()),
        ts("lean_expr_dbg_to_string", Inner, boundary::dbg_to_string::<C>()),
        ts("lean_expr_equal", Inner, boundary::equal::<C>()),
        ts("lean_expr_eqv", Inner, boundary::eqv::<C>()),
        ts("lean_expr_equal_budgeted", Inner, boundary::equal_budgeted::<C>()),
        ts("lean_expr_eqv_budgeted", Inner, boundary::eqv_budgeted::<C>()),
        ts("lean_expr_instantiate_level_params", Inner, super::terms::levels::instantiate_level_params_ext::<C>()),
        ts("lean_find_ext_expr", Inner, boundary::find_ext::<C>()),
        ts("lean_find_expr", Inner, boundary::find::<C>()),
        ts("lean_expr_has_loose_bvar", Inner, boundary::has_loose_bvar::<C>()),
        ts("lean_expr_instantiate", Inner, boundary::instantiate::<C>()),
        ts("lean_expr_instantiate1", Inner, boundary::instantiate1::<C>()),
        ts("lean_expr_instantiate_range", Inner, boundary::instantiate_range::<C>()),
        ts("lean_expr_instantiate_rev", Inner, boundary::instantiate_rev::<C>()),
        ts("lean_expr_instantiate_rev_range", Inner, boundary::instantiate_rev_range::<C>()),
        ts("lean_expr_lift_loose_bvars", Inner, boundary::lift_loose::<C>()),
        ts("lean_expr_lower_loose_bvars", Inner, boundary::lower_loose::<C>()),
        ts("lean_expr_lt", Inner, boundary::expr_lt::<C>()),
        ts("lean_expr_mk_app_data", Inner, boundary::mk_app_data::<C>()),
        ts("lean_expr_mk_data", Inner, boundary::mk_data::<C>()),
        ts("lean_expr_quick_lt", Inner, boundary::expr_quick_lt::<C>()),
        ts("lean_replace_expr", Inner, boundary::replace::<C>()),
        ts("lean_kernel_check", Inner, env::kernel_check::<C>()),
        ts("lean_kernel_whnf", Inner, env::kernel_whnf::<C>()),
        ts("lean_kernel_is_def_eq", Inner, env::kernel_is_def_eq::<C>()),
        t("lean_elab_add_decl", "_private.Lean.Environment.0.Lean.Environment.addDeclCheck", Inner, env::add_decl_check::<C>()),
        t("lean_elab_add_decl_without_checking", "_private.Lean.Environment.0.Lean.Environment.addDeclWithoutChecking", Inner, env::add_decl_without_checking::<C>()),
        t("lean_add_decl", "Lean.Kernel.Environment.addDeclCore", Inner, env::kernel_add_decl::<C>()),
        t("lean_add_decl_without_checking", "Lean.Kernel.Environment.addDeclWithoutChecking", Inner, env::kernel_add_decl_without_checking::<C>()),
        ts("lean_level_eq", Inner, boundary::level_beq::<C>()),
        t("lean_mk_cases_on", "Lean.mkCasesOnImp", Inner, env::mk_cases_on_imp::<C>()),
        ts("lean_level_mk_data", Inner, boundary::level_mk_data::<C>()),
        ts("lean_infer_type", Inner, boundary::infer_type::<C>()),
        ts("lean_is_expr_def_eq", Inner, boundary::is_def_eq::<C>()),
        ts("lean_is_level_def_eq", Inner, boundary::is_level_def_eq::<C>()),
        ts("lean_synth_pending", Inner, boundary::synth_pending::<C>()),
        ts("lean_whnf", Inner, boundary::whnf::<C>()),
        ts("lean_instantiate_expr_mvars", Inner, boundary::instantiate_mvars::<C>()),
        ts("lean_instantiate_level_mvars", Inner, boundary::instantiate_lmvars::<C>()),
        t("lean_eval_check_meta", "_private.Lean.Environment.0.Lean.Environment.evalCheckMeta", Inner, env::eval_check_meta::<C>()),
        ts("lean_eval_const", Inner, env::eval_const::<C>()),
        t("lean_eval_main", "_private.Lean.Shell.0.Lean.runMain", Inner, env::run_main::<C>()),
        ts("lean_run_init", Inner, env::run_init::<C>()),
        ts("lean_mark_non_native_module", Inner, env::mark_non_native_module::<C>()),
        ts("lean_imported_consts_cache_new", Inner, env::imported_consts_cache_new::<C>()),
        ts("lean_imported_consts_find_entry_cached", Inner, env::imported_consts_find_entry_cached::<C>()),
        ts("lean_imported_consts_find_mod_idx_cached", Inner, env::imported_consts_find_mod_idx_cached::<C>()),
        ts("lean_imported_extra_consts_find_entry_cached", Inner, env::imported_extra_consts_find_entry_cached::<C>()),
        ts("lean_imported_extra_consts_find_mod_idx_cached", Inner, env::imported_extra_consts_find_mod_idx_cached::<C>()),
    ]
}

/// Register the meta layer's externs as the host's replacements of Lean's.
pub fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    for x in table::<C>() {
        assert!(!matches!(x.model, Model::Opaque | Model::Effect), "{}: an extern that may reach outside the process is the runtime's", x.lean);
        let Own::Typed(sig) = x.own else { unreachable!("the meta layer's externs are typed") };
        rt.over_typed(x.lean, lean_rt::typed::Typed { imp: x.imp, sig });
    }
}

#[cfg(test)]
mod tests {
    use lean_rt::externs::Model;
    use lean_rt::images::Images;
    use lean_rt::interp::Own;
    use lean_rt::region::module_data;
    use rustc_hash::{FxHashMap, FxHashSet};

    /// The generated calls (`lean-rt/src/calls.rs`) are `calls.list`'s, as `leap-views calls` writes them: its table in
    /// the list's order, and each function's stub the index of its own row. A text merge of two branches' additions to
    /// both files gives two functions one index, which compiles and calls the other's Lean function.
    #[test]
    fn calls_match_their_list() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-rt/src");
        let list = std::fs::read_to_string(root.join("calls.list")).expect("calls.list");
        let rows: Vec<(&str, &str)> = list.lines().filter(|l| !l.trim().is_empty())
            .map(|l| l.split_once(" as ").map(|(n, a)| (n.trim(), a.trim())).expect("a `NAME as ALIAS` row")).collect();
        let table: Vec<&str> = lean_rt::calls::CALLS.iter().map(|(n, _)| *n).collect();
        assert_eq!(table, rows.iter().map(|(n, _)| *n).collect::<Vec<_>>(), "calls.rs's table is not calls.list's: regenerate it");
        let source = std::fs::read_to_string(root.join("calls.rs")).expect("calls.rs");
        for (k, (_, alias)) in rows.iter().enumerate() {
            let at = source.find(&format!("pub fn {alias}<")).unwrap_or_else(|| panic!("calls.rs has no {alias}: regenerate it"));
            let stub = &source[at..][source[at..].find("call_stub(").expect("a stub") + "call_stub(".len()..];
            let n: usize = stub[..stub.find(',').expect("a stub index")].parse().expect("a stub index");
            assert_eq!(n, k, "{alias} calls stub {n}, not its row {k}: regenerate calls.rs");
        }
    }

    /// Lean's externs (those of Init, Std and Lean, as their IR declares them) against the runtime's and the meta
    /// layer's tables: each row names a constant Lean declares `@[extern]` with the row's symbol and of the row's
    /// kind, and its primitive takes and gives what the declaration passes (arity, borrowing, scalar and result
    /// types); the externs that no row and no Lean `@[export]` implements are `externs_missing.txt`.
    #[test]
    fn tables_match_lean_externs() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-meta");
        let out = std::process::Command::new("lean").arg("--print-prefix").current_dir(&dir).output().expect("running lean");
        let lib = std::path::PathBuf::from(String::from_utf8(out.stdout).expect("utf-8").trim()).join("lib/lean");
        let im = Images::imported(vec![lib], &["Init", "Std", "Lean"].map(|m| lean_rt::obj::Obj::<lean_rt::views::Name>::of_str(m).persist()), &mut |_| None).expect("Lean's images");
        // Each extern's symbols, each constant's `ConstantInfo` tag, and the symbols Lean code exports.
        let (mut externs, mut kinds, mut exported) = (FxHashMap::default(), FxHashMap::default(), FxHashSet::default());
        let mut heads = FxHashMap::default();
        for i in 0..im.modules().len() {
            if let Some(ds) = Images::ir_decls(&im.modules()[i]) {
                for d in ds.iter() {
                    let h = lean_rt::ir::decode_head(d);
                    let name = lean_rt::name::to_string(h.name());
                    if let Some(syms) = &h.ext {
                        externs.insert(name.clone(), syms.clone());
                    }
                    heads.insert(name, h);
                }
            }
            let root = im.olean(i).expect("an .olean")[2].root();
            let (ns, cs) = (root.field(module_data::CONST_NAMES), root.field(module_data::CONSTANTS));
            for k in 0..ns.array_size() {
                kinds.insert(lean_rt::name::to_string(ns.array_get(k).downcast().expect("const name")), cs.array_get(k).tag());
            }
            if let Some(es) = Images::entries(root, "Lean.exportAttr") {
                for k in 0..es.array_size() {
                    exported.insert(lean_rt::name::to_string(es.array_get(k).field(1).downcast().expect("export name")));
                }
            }
        }
        type H = super::MetaHost<crate::meta::Meta>;
        let rows: Vec<(&str, &str, Model, Own)> = lean_rt::externs::table::<H>().into_iter().chain(super::table::<crate::meta::Meta>())
            .map(|x| (x.symbol, x.lean, x.model, x.own)).collect();
        // Definitions of `pure` or the like, which take the world and only say what becomes of an object's memory.
        const MEMORY: [&str; 5] = ["Runtime.deepCopy", "Runtime.forget", "Runtime.hold", "Runtime.markMultiThreaded", "Runtime.markPersistent"];
        let mut wrong = Vec::new();
        for &(symbol, lean, model, own) in &rows {
            // `ConstantInfo` tags: axiomInfo 0, defnInfo 1, opaqueInfo 3, ctorInfo 6.
            let tag = match model { Model::Axiom => 0, Model::Definition | Model::Effect => 1, Model::Opaque | Model::Inner => 3, Model::Constructor => 6 };
            if kinds.get(lean) != Some(&tag) {
                wrong.push(format!("{lean}: {model:?}, Lean's ConstantInfo tag {:?}", kinds.get(lean)));
            }
            if !externs.get(lean).is_some_and(|syms: &Vec<String>| syms.iter().any(|s| s == symbol)) {
                wrong.push(format!("{lean}: {symbol}, Lean's extern symbols {:?}", externs.get(lean)));
            }
            let Own::Typed(sig) = own else { unreachable!("the extern tables are typed") };
            if let Some(Err(e)) = heads.get(lean).map(|h| sig.check(h)) {
                wrong.push(format!("{lean}: {e}"));
            }
            // Input and output take the token of the world: what does is noted, or said to stay inside.
            let world = heads.get(lean).is_some_and(|h| h.params.iter().any(|p| p.ty == lean_rt::ir::Ty::Void));
            if world && !matches!(model, Model::Opaque | Model::Inner | Model::Effect) && !MEMORY.contains(&lean) {
                wrong.push(format!("{lean}: {model:?} takes the world"));
            }
        }
        assert!(wrong.is_empty(), "rows that differ from Lean's declarations:\n{}", wrong.join("\n"));
        let implemented: FxHashSet<&str> = rows.iter().map(|r| r.1).collect();
        let mut missing: Vec<&str> = externs.iter()
            .filter(|(n, syms)| !implemented.contains(n.as_str())
                && !syms.iter().any(|s| exported.contains(s) || lean_rt::capi::symbol_address(s).is_some()))
            .map(|(n, _)| n.as_str()).collect();
        missing.sort();
        let listed: Vec<&str> = include_str!("externs_missing.txt").lines().collect();
        if missing != listed {
            eprintln!("Lean's externs without an implementation:\n{}", missing.join("\n"));
        }
        assert_eq!(missing, listed, "externs_missing.txt is not the list of Lean's externs without an implementation");
    }
}
