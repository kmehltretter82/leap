//! The extension states in a proof's child (`lean_rt::proof_state`).
use super::Exts;

lean_rt::proof_state! {
    [] Exts as Exts;
    given_back:
        base, applied, carried, added_at, current_epoch;
    ends:
        enclosing_scopes, enclosing_bind_caches, binding_closure_target, realizations, retired_bindings,
        forwarded_prefix, forwarded_exts, forwarded, frames_epoch, checked_env, record_layers, open_record_layers,
        last_record_layer, live_reads, settled_record_layer, layered_bases, retired, retired_revision,
        retired_views, discarded, live_epochs, reader_live_epochs, lean_ir_self, scope_log, scope_seen,
        module_changes, versions, free_versions, empty_version, version_scopes, version_changes,
        version_records, version_undo, dead_versions, checked_views, frozen_lsp_versions, retired_objects,
        epochs, realization_exts, realization_ext_replays, journal_payloads, preliminary_consts, async_views,
        async_cache, diagnostic_env, pinned_catch_ups, code_ran, code_left, handler_code, resolved_ir,
        scoped_fids, eval_scopes, eval_scoped, import_roots;
    fixed:
        artifacts, is_build_image, compiler_entries, persistent_registry, builtin_attributes,
        published_extensions, published_declarations, imports, import_plan, imported_paths, dependency_layer,
        layers_ready, main_module, order, imported_order, scoped_dependency_layer, scoped_entries_layer,
        scoped_imports, dependency_states, source_map_states, lane_source_map_states, lane_namespaces_cache,
        lane_mode, single_module_mode, lane_ignore_zygote_deps, lane_invalidated_deps, lane_dependency_states,
        lane_scoped_finalized, lane_published_layer, lane_entry_keys, lane_entry_key_ids, lane_entry_sources,
        lane_project_entry_keys, visible, module_error, project, record_module, entries_layer,
        mapped_build_regions, is_artifact_module;
    remade:
        checked_states, closure_bind_cache, closure_bind_cache_key, scope_witness, record_takers, headers, imported_modules,
        build_data, extra_owners, ir_regions, build_ir_cache, dep_dup_owners, shadowed_imported_fids,
        module_idx_memo, previous_idx_memo, ir_states, ir_sources, server_states, server_images,
        ordered_entries, empty_import_entries, checked_extensions, import_states, import_built, envs,
        resolve_env, consts, realized_view, find_memo, imported_consts, public_axioms, module_indices,
        visible_rank_cache, scoped_descrs, namespaces_cache, imported_states, module_constant_map,
        imported_constant_map, imported_const2modidx, imported_consts_cache, entry_keys, entry_key_ids,
        entry_sources, project_entry_keys, class_extension, symm_ext, symm_trie_cache, fun_ind_info_ext,
        congr_kinds_ext, namespaces_ext, env_exts_ref_fn, local_exts_scanned, local_exts, persistent_ext_names,
        image_entry_tables, ext_entry_meta, module_data_views, module_data_objects, lazy_values,
        lazy_type_handles, lazy_tries, library_search, rewrites, initial, replay_local,
        registered_ext_names_cache, project_ext_index, empty_import_states, parser_ext_idx, parser_lazy_fns,
        summary_merge_fns, summary_cache, regular_init_ext_idx, not_regular_init_key, not_regular_init,
        ext_record_buckets, decl_entries_mod, decl_entries_cache, decl_entries_memo_key, decl_entries_memo,
        compiler_entries_mod, compiler_entries_cache, simple_scoped_decode, keyed_decls_decode_fn,
        keyed_decls_add_fn, cached_keyed_decodes, warmed_keyed_images, unwarmable_keyed_images,
        unmodified_export_empty, warmed_unmodified_pexts, name_cache_anchor, name_cache_len, image_by_name,
        module_id_by_name, decoded, record_entries, registries, found, found_imported, found_imported_public,
        branch_module_uses;
    numbers:
        excluded;
}
