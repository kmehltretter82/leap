//! The elaborator's state in a proof's child (`lean_rt::proof_state`).
use super::MetaHost;
use crate::elab::Elab;
use crate::elab::command_state::{CommandRoots, CommandState};
use crate::meta::Meta;

lean_rt::proof_state! {
    [] Elab<Meta> as Elab;
    given_back:
        m, messages, task_logs, task_had_err_or_sorry, command, effects, compile_queue, inline_marks,
        implemented_by, aux_decls, unlinted_realizations, branch_realized, decl_kernel, overtaken,
        new_entries;
    ends:
        reference, task_log_depth, core_msg_base, live_add_decl, commands_running, defer_task_logs,
        pending_diagnostics, traces, trace_floor, command_pos, end_of_input, decl_short, aux_rec_decls,
        suppress_tactic_hygiene, closed_opening, command_scope, deriving_quot_scope, deriving_ref,
        syntax_ranges, section_fvars, decl_doc_lctx, let_recs_to_lift, target_height, pending, level_errors,
        synth, synth_refs, stuck_tc_mvars, level_names, scope_level_names, extra_level_names, next_param_idx,
        mvar_errors, may_postpone, err_to_sorry, check_deprecated, tactic_recover, tactic_lctx,
        heed_elab_as_elim, simp_last_unify_failed, simproc_fired, run_tactics, errors, depth, discarding_errors,
        expr_stx, info, info_readers, fixed_elabs, fixed_elab_base, do_actions, do_action_base, auto_bound,
        auto_bound_forbidden, command_aux_commits, after_compile, after_compile_ranges, decl_quotation,
        class_def_checks, native_tactic_unhandled, aux_restore, decl_name, aux_name_base, aux_name_idx,
        aux_name_parents, decl_attrs, decl_attr_lists, branch_decls, linter_realized, in_imported_realization,
        realization_local_consts, realization_matcher_skip, realization_aux_lemma_skip, superseded,
        abandoned_theorem, realized_undo, realized_kernel_groups, realized_kernel_group_of, realizing,
        read_selected, proof_branch_starts, realizing_env_len, replayed, async_branch, async_proof,
        command_heartbeats, arith_atom_zeta, in_example, command_records, command_exporting, pending_matcher,
        in_pattern, holes_as_synthetic_opaque, ignore_tc_failures, save_rec_app_syntax, suppress_elab_errors,
        incremental_by, tac_incremental, pattern_refinement, sorry_marker_decls, task_made,
        realization_barriers, reused_at, scheduled_proof, takes_up_code, module_marks, module_matchers, module_aux_lemmas;
    fixed:
        proof_readers, k, project_options, in_file, command_aux_name_idx, environment_scopes, module_records,
        module_messages, parser_view, file_text, file_lines, parser_frontend, module, module_file, trace,
        trace_simp, trace_omega, realizations_off, refused_consts, compiled, deprecated_syntax;
    remade:
        simp_unify_failed, simp_red, simp_param_deps, simp_const_thms, simp_const_thms_decl, simp_local_blocks,
        grind_norm_cache, grind_prio_cache, omega_heads, term_reader, builtin_simprocs, extra_mod_uses_of,
        lean_handlers, macro_candidates_of, dep_macro_of;
    numbers:
        reset_generation, proof_run_epochs, decl_kernel_seq, next_scope_id, grind_meta_epoch, grind_norm_gen,
        grind_prio_gen, handler_meta_epoch, handler_state_version, simp_arg_ids, app_builder_fresh;
}

lean_rt::proof_state! {
    [] CommandState as CommandState;
    given_back:
        roots, realized_by;
    ends:;
    fixed:;
    remade:;
    numbers:;
}

lean_rt::proof_state! {
    [] CommandRoots as CommandRoots;
    given_back:
        definitions, decl_refs, suppressed_decls, marked_meta, async_realized, main_projections,
        branch_only_realized, private_realizations, dropped_realized, proof_branches, realized_consts, mod_uses,
        held_realizations, realized_for, realizations_of;
    ends:
        scope, scopes, file_namespaces, eqn_thm_owner, realization_env_len, realization_offsets, unsafe_cliques,
        equation_views, realizations_enabled;
    fixed:
        outermost_opening, declaration_options, extern_decls, module_macros, macro_seq;
    remade:;
    numbers:
        realization_owners_generation;
}

lean_rt::proof_state! {
    [] MetaHost<Meta> as MetaHost;
    given_back:
        dynamic_imports, exts;
    ends:
        elab, proofs, hs, sync, reducibility, simp_runs, in_diagnostic_run, realize_scope, proof_run_epoch,
        core_state, realizing, command, lean_frames, command_aux, adds_native, tasks, eval_envs, eval_envs_held,
        macro_stacks, term_states, unfold_failure, fresh_marks, message_scope, formatting_message,
        sync_kernel_refusals, log_at_kernel_refusal, has_tag_depth, thrown_environment, forward_depth,
        applied_parser_effects, forwarding_parser_entries, frame_options, outer_scopes, opened, scope_frame,
        expanded_macro_decls, parsing, frozen_mctxs;
    fixed:
        waiting_root,
        console_to_process, source, source_text, file_name_obj, native_lib, native_stale, pending_inits,
        program_inits, parser_collectors, initialized_images, initializer_failures, imported_regular_inits,
        imported_regular_inits_ready, imported_fns_len, pending_at_start, active_image_scope, file_setup,
        frontend_option_decls, im, fns, completion, record_exts, core_macro_kinds, core_tactic_kinds,
        deprecated_args, keyed_attrs, core_modules, diagnostic_file;
    remade:
        names, native_names, persistent_name_memo, name_memo, ident_raws, term_fns, info_empty_mctx,
        info_body_name, info_elab_ext_indices, info_elaborators_key, info_elaborators, boxed_fn_cache,
        info_conv, can_unfold_elabs, live_inst_cache, direct_inst_cache, find_neg_cache, info_projection,
        info_history, macros, macro_extension, macro_state, tactic_extension, tactic_state, do_builtins,
        tactics, commands, terms, reducible_target_cache, unfold_reducible_caches, ematch_unassigned,
        alpha_share_dummy, alpha_share_scratch, smart_unfolding_cache, option_diff_cache,
        simp_reducible_cfg_cache, simp_method_const_cache, simp_bases_cache, simp_closest_cache,
        simproc_bases_cache, simprocs_cache, builtin_grind_simprocs, simp_congr_cache, simp_state_caches,
        grind_simprocs, grind_symbol_prios, grind_attr_simprocs, grind_ext_names, grind_parents, overlays,
        lean_parsers, options_memo, keyed_configs, empty_lctx, section_vars, open_decls_cache, last_cmd_stx,
        format_names, reserved_preds, macro_methods;
    numbers:
        info_epoch, linter_instructions, linter_time, handler_state_version, core_tactics, core_depth, runs,
        diagnostic_runs, realize_overflow_runs, proof_run_counts, proof_overflow_runs, run_lmvar_counts,
        diagnostic_run_lmvar_counts, proof_run_lmvar_counts, simp_counts, sync_instr, lean_commands;
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    /// The process's and the threads' own cells that a proof can reach, by file, and by what becomes of a proof's
    /// changes, as for the fields above.
    const CELLS: &[(&str, &[(&str, &str)])] = &[
        ("given_back: records and module uses in `Output`", &[
            ("src/elab/lean_meta.rs", "RECORDS RECORD_REVISION PROOF_USES OWN_USES DROPPED_USES"),
        ]),
        ("ends: of a running call, declaration, quotation or command, or of the child itself", &[
            ("lean-rt/src/capi.rs", "CURRENT TRAPPED"),
            ("lean-rt/src/interp.rs", "FILE_NAME_CAPI COMMAND_RUNTIME"),
            ("lean-rt/src/obj.rs", "FORKED OWN_CHUNKS FREE FREE_IN_USE RELEASES DROPPED_PROMISES WATCH"),
            ("lean-rt/src/patches.rs", "ACTIVE"),
            ("lean-rt/src/prims/io.rs", "DROPPED_BUFFERS"),
            ("lean-rt/src/prims/uv/handles.rs", "CURRENT FAILURE"),
            ("lean-rt/src/segv.rs", "GUARD THREAD_GUARD FRAMES HANDLER"),
            ("lean-rt/src/tasks/blocking.rs", "PENDING_WORK"),
            ("lean-rt/src/tasks/mod.rs", "COMPLETION_GENERATION COMPLETION_WAIT SHARED_STATE ALARMS"),
            ("src/elab/hygiene.rs", "QUOT"),
            ("src/elab/lean_meta.rs", "CORE_STATE_ACTIVE LOG_EPOCH RUNNING_PROGRAM"),
            ("src/elab/lean_meta/lend.rs", "SLOT"),
            ("src/elab/lean_meta/options.rs", "INHERITED"),
            ("src/elab/lean_meta/proof_child.rs", "WRITER RUNNING COUNT WAITED MODULE"),
            ("src/meta/ex.rs", "PENDING HAS_PENDING"),
            ("src/stack.rs", "BASE THREAD_BASE EXCEEDED"),
        ]),
        ("fixed: of the build, the imports, the process or a test", &[
            ("lean-rt/src/interp.rs", "ATTEMPTS CLOCK CLOCK_READS EVALUATIONS ORDER PENDING PENDING_PROMISE PUT_ID STDERR_LINES TASK_UV_TEST"),
            ("lean-rt/src/ir.rs", "PACKED_TABLES PACKED_TABLE_LOCK"),
            ("lean-rt/src/learned.rs", "DECODED LEARNING"),
            ("lean-rt/src/native.rs", "MODULES"),
            ("lean-rt/src/obj.rs", "CHUNK_LAYOUT EXTERNAL_FINALIZERS FINALIZED GLOBAL_HAS_IMPURE IMMUTABLE_MAX IMMUTABLE_MIN IMMUTABLE_RANGES"),
            ("lean-rt/src/typed.rs", "SEEN"),
            ("lean-rt/src/view.rs", "TABLE"),
            ("src/elab/lean_meta.rs", "ALLOW_STARTUP_PACK_CREATE BUILD_MODULES COLD_FP_HASHER DEPENDENCY_IMAGES DIRECT_IMPORTS FAIL_SCOPE_OP IMPORTS INHERITED INHERITED_EXTERNS MULTI_MODULE_BUILD PROBED PROGRAM_ROOTS REGION_HEADERS STARTUP_PACK STARTUP_ROOTS TOOLCHAIN TOOLCHAIN_RENAMES"),
            ("src/elab/lean_meta/env.rs", "ZYGOTE_ARENA"),
            ("src/elab/lean_meta/handles/own.rs", "VERIFY"),
            ("src/elab/lean_meta/precompiled.rs", "EXPORT_HANDLES LOADED LOADED_EXPORTS NATIVES NATIVES_LOADED PRECOMPILED STARTUP_SCOPE"),
            ("src/elab/lean_meta/terms/normalize.rs", "PRED_LOG PRED_RESULT"),
            ("src/elab/lean_meta/terms/transform.rs", "STEPS UNFOLD_NATIVE_VISITS"),
            ("src/env.rs", "TABLE ZYGOTE_CONST_ARENA"),
            ("src/meta/ex.rs", "COUNTERS"),
            ("src/meta/mod.rs", "TRACE_FLAGS"),
        ]),
        ("remade: kept answers and scratch space", &[
            ("lean-rt/src/capi.rs", "CLASSES CLAIMED INIT"),
            ("lean-rt/src/ir.rs", "LOCAL_PACKED_DECODED"),
            ("lean-rt/src/native.rs", "BIG_INTS STRS"),
            ("lean-rt/src/region.rs", "H_EXPORTED"),
            ("src/elab/lean_meta/lrat.rs", "FORMAT_BUF"),
            ("src/elab/lean_meta.rs", "TERM_ELAB_KINDS TERM_ELAB_KINDS_READY TERM_ELAB_KIND_CACHE"),
            ("src/elab/lean_meta/lcnf.rs", "INDEX COLLECTOR_SCRATCH EMPTY_PHM_ADDR"),
            ("src/elab/lean_meta/lcnf_simp.rs", "SIMP_SCRATCH"),
            ("src/elab/lean_meta/syntax.rs", "LARGE"),
            ("src/elab/lean_meta/terms.rs", "SEEN H"),
            ("src/elab/stx_tmpl.rs", "PARSED"),
            ("src/info.rs", "MEMO"),
            ("src/term.rs", "SEEN"),
        ]),
        ("numbers: identities, clocks and measurements that no result shows", &[
            ("lean-rt/src/load/directory.rs", "NEXT"),
            ("lean-rt/src/obj.rs", "NEXT_OWNER IMMUTABLE_EPOCH"),
            ("lean-rt/src/prims/sys.rs", "START"),
            ("lean-rt/src/region.rs", "NEXT"),
            ("lean-rt/src/tasks/mod.rs", "NEXT_RUNTIME_ID"),
            ("src/elab/command_state.rs", "STAMPS"),
            ("src/elab/environment_scopes.rs", "CLOCK"),
            ("src/elab/lean_meta.rs", "COMPILE_INSTRUCTIONS"),
            ("src/elab/lean_meta/handles.rs", "NEXT"),
            ("src/elab/lean_meta/lend.rs", "META_EPOCH"),
            ("src/elab/lean_meta/meters.rs", "PUBLICATIONS ENABLED COUNTS"),
            ("src/elab/lean_meta/options.rs", "SNAPSHOTS"),
            ("src/elab/lean_meta/proof_child.rs", "NEXT"),
            ("src/elab/mod.rs", "NEXT_MARKER_ID"),
            ("src/env.rs", "SERIAL"),
            ("src/info.rs", "NEXT NEXT_ID"),
            ("src/meta/discr.rs", "NEXT"),
            ("src/meta/ex.rs", "SWALLOWED DEFERRED"),
            ("src/meta/mod.rs", "NEXT"),
            ("src/modules.rs", "NEXT"),
        ]),
    ];

    /// The cells in the sources of the elaborator, the native engine and the runtime.
    fn cells() -> BTreeSet<(String, String)> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut todo: Vec<_> = ["src/elab", "src/meta", "src/info", "lean-rt/src"].map(|d| root.join(d)).into();
        todo.extend(["src/term.rs", "src/info.rs", "src/env.rs", "src/modules.rs", "src/stack.rs"].map(|f| root.join(f)));
        let mut found = BTreeSet::new();
        while let Some(path) = todo.pop() {
            if path.is_dir() {
                todo.extend(std::fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
                continue;
            }
            let file = path.strip_prefix(root).unwrap().to_str().unwrap().to_owned();
            if !file.ends_with(".rs") || file.contains("test") || file.ends_with("proof_state.rs") { continue; }
            let text = std::fs::read_to_string(&path).unwrap();
            for line in text.lines() {
                let line = line.trim_start();
                let line = line.strip_prefix("thread_local! { ").unwrap_or(line);
                let line = match line.strip_prefix("pub") { Some(rest) => rest.split_once(' ').map_or("", |(_, l)| l), None => line };
                let Some((name, ty)) = line.strip_prefix("static ").and_then(|l| l.split_once(':')) else { continue };
                let ty = ty.split(" = ").next().unwrap();
                if ["Cell", "Mutex", "RwLock", "Once", "Lazy", "Atomic", "Condvar", "Slot", "Scratch"].iter().any(|cell| ty.contains(cell)) {
                    found.insert((file.clone(), name.to_owned()));
                }
            }
        }
        found
    }

    /// A cell that a proof changes and that its child keeps to itself is lost to the module. A new one belongs in
    /// `CELLS`, under what becomes of it.
    #[test]
    fn a_proofs_child_accounts_for_every_cell() {
        let listed: BTreeSet<_> = CELLS.iter().flat_map(|(_, files)| files.iter())
            .flat_map(|(file, names)| names.split(' ').map(|name| (file.to_string(), name.to_owned()))).collect();
        let found = cells();
        assert_eq!((found.difference(&listed).collect::<Vec<_>>(), listed.difference(&found).collect::<Vec<_>>()), (vec![], vec![]), "cells that are not listed, and listed ones that are gone");
    }
}
