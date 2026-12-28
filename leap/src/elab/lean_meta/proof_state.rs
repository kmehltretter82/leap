//! The elaborator's state in a proof's child (`lean_rt::proof_state`).
use super::MetaHost;
use crate::elab::Elab;
use crate::elab::command_state::{CommandRoots, CommandState};
use crate::meta::Meta;

lean_rt::proof_state! {
    [] Elab<Meta> as Elab;
    given_back:
        m, messages, task_logs, task_had_err_or_sorry, command, effects, compile_queue, inline_marks,
        implemented_by, aux_decls, unlinted_realizations, branch_realized, decl_kernel, realizations_compiled,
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
        realization_barriers, scheduled_proof, module_marks, module_matchers, module_aux_lemmas;
    fixed:
        proof_readers, k, project_options, in_file, command_aux_name_idx, environment_scopes, module_records,
        module_messages, parser_view, file_text, file_lines, parser_frontend, module, module_file, trace,
        trace_simp, trace_omega, realizations_off, refused_consts, definitions_compiled, deprecated_syntax;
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
        console_to_process, source, source_text, file_name_obj, native_lib, native_stale, pending_inits,
        program_inits, initialized_images, initializer_failures, imported_regular_inits,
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
