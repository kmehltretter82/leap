//! The runtime's state in a proof's child (`crate::proof_state`).
use super::{Host, Rt};

crate::proof_state! {
    [H: Host] Rt<H> as Rt;
    given_back:
        externs_reached, io, file_name_observed;
    ends:
        stack, host, trapped_frames, frames, initializing, tasks, background_tasks, import_thunks, absorbing,
        taken, shared_refs, changed_cells;
    fixed:
        signature_errors, calls, linked, by_name, inherited_by_name, imported_names, registered_suffixes, prims,
        overrides, specialized, reduced_original, exported_original, export_symbols, inits, ir_dup_collisions,
        extern_links, uninitialized, trace, check_ownership, trace_frames, profile, init_order,
        initialized_startup, init_origins, native, fallback_native, file_name_ptr, directory_key, learning,
        pure_constants, shared_init_roots;
    remade:
        fns, entry, categories, inline_bodies, primitive_builtins, prepared, slots_cache;
    numbers:
        meter;
}
