//! The native engine's state in a proof's child (`lean_rt::proof_state`).
use super::Meta;

lean_rt::proof_state! {
    [] Meta as Meta;
    given_back:
        st, env, info, modules, kernel_pending, kernel_missed, zeta_delta_set, aux;
    ends:
        view, in_public_scope, exported_lookup, stashed_views, realization_stores, realization_envs,
        realization_memos, membership_pool, fvars, ctx_nodes, ctx_membership, ctx_names, ctx_bis,
        custom_inst_ctxs, lctx, mvars, lazy_mvar_tys, eval_arena, user_names, massign, massign_epoch, dassign,
        lmvars, lassign, lassign_epoch, trail, diagnostic_versions, tactic_owners, postponed, reference,
        defeq_context, depth, native_mctx_scopes, level_assign_depth, transparency, eta_struct, smart_unfolding,
        zeta_delta, zeta_tracked, whnf_let_mvar, infer_dep_mvar, infer_dep_alias, cache_infer_type,
        reduction_diagnostics, at_matcher, can_unfold_custom, mvars_to_abstract, cfg, opts, dq, hidden,
        hidden_added, branch_view, branch_viewing, hidden_instances, hb, synth, trace_journal,
        refused_exponents, active_ns, unification_hint_scope, hint_overlay, overlay_hints_sig,
        overlay_red_changes, overlay_red_hash, local_insts, local, erased_insts, snap_path, points,
        max_unfrozen_m, max_unfrozen_l, undone, delayed_wb_epoch, delayed_wb_prev, wb_prev_undo,
        compressed_from, reassigned_m, reassigned_l, last_lassign_change, state_ids, pending_norm, undo_floors,
        defeq_depth, recursion_depth, track, dirty_m, dirty_l, running_proofs, refusal_source, overlay_touched,
        overlay_entries, open_overlays, simp_only_overlay, record_layer, layer_used, entry_journals, exporting,
        restore_view_only, lazy_lets, lazy_let_xs, searching, searched_hidden, environment_limit,
        realization_parent, lasting;
    fixed:
        project_opts, k, kernel, root_kernels, kernel_replayed, kernel_lane_extra, kernel_deferred,
        kernel_preinstalled, ws_kernel_preinstalled, visible, visible_constants, import_revision, loaded,
        import_all_modules, import_rank, trace_tc, trace_defeq, trace_tc_stats, data_names;
    remade:
        checkpoint_tables, simp_entries, caches_red, ctx_remaps, ctx_remap_nodes, ctx_remap_step,
        active_remap_kid, active_remap_locals, active_remap_undo, ctx_remap_ids, ctx_remap_base_ver, syntactic,
        closed_let_to_have, config_stash, inst_trie, caches, trie_visibility, hint_index, imv_memo, whnf_memo,
        infer_memo, free_whnf_memos, free_custom_caches, free_infer_memos, xcache, xcands, fvbound, memo_pool,
        found, recent_finds, seen_cache_stamp, seen_cache_gen, seen_cache;
    numbers:
        view_epoch, environment_generation, branch_view_changes, entries_version, next_native_mctx_scope,
        next_zeta_tracking_id, can_unfold_id, lean_fresh, branch_aux_revision, fresh, assign_epoch,
        next_state_id, undo_epoch, xcache_store_seq, proofs_started;
}
