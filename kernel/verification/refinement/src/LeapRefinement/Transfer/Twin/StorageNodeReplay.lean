module

public import LeapRefinement.Transfer.ReplyAgreement
meta import LeapRefinement.Transfer.Derive

/-! Shared reply-agreement source equations for storage reads and packed-node views. -/

public section

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.packed_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached
  with "0.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.extra_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_uncached
  with "0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.level_args_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_uncached
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.unpack_levels_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed
  with "0.1.0" "0.2.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.free_bound_lookup_base_loop_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base_loop
  with "0.7.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.free_bound_lookup_base_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_bound_lookup_base
  with "0.7.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.free_slow_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.free_slow
  with "0.7.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.PackedNode.decode_view.i1939836437_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i1939836437.LeapRefinement.Host.Twin.Bodies.L004_4
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_packed_L000_9_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3351357094.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_nats_L000_9_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2805640494.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.index_strs_L000_10_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1803398216.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.scope_backend.PackedNode.decode_view.i1060987585_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i1060987585.LeapRefinement.Host.Twin.Bodies.L004_4
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.FixedInputReplay.unpack_packed_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed
  with "0.1.0" "0.2.0" "0.4.0" "0.5.0" "0.6.0"

derive_transfer_source Leap.Host.Transfer.storage_view_extra_call_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU322.call
  with "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.nbe_view_extra_call_src
  from Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU322.call
  with "0.0.0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.PackedNode.decode_view.i270342682_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i270342682.LeapRefinement.Host.Twin.Bodies.L006_6
  with "1.0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.PackedNode.decode_view.i4014754759_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i4014754759.LeapRefinement.Host.Twin.Bodies.L006_3
  with "1.0.0.1.0"

derive_transfer_source Leap.Host.Transfer.projection_extra_pair_index_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i3110139888.LeapRefinement.Host.Twin.Bodies.L000_8
  with "0.0"

derive_transfer_source Leap.Host.Transfer.projection_level_arg_index_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1739470851.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.same_packed_loop_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed_loop
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.same_packed_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.same_packed
  with "0.1.0" "0.2.0" "0.4.0" "0.5.0" "0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.StorageView.decode_view_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.decode_view
  with "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.private_unpack_uncached_closure_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_uncached.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU322.call
  with "0.1.0"

derive_transfer_source Leap.Host.Transfer.private_unpack_uncached_loop_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_uncached_loop
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.private_arena_get_uncached_packed_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i547887043.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.private_arena_get_uncached_level_args_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i972700126.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.private_arena_get_uncached_nats_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i3551584243.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.private_arena_get_uncached_strs_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i1761229317.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

derive_transfer_source Leap.Host.Transfer.private_arena_get_uncached_bytes_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i2381124240.LeapRefinement.Host.Twin.Bodies.L000_8
  with "0.0"

derive_transfer_source Leap.Host.Transfer.private_decode_view_unpack_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i2285894600.LeapRefinement.Host.Twin.Bodies.L003_6
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.unpack_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_uncached
  with "0.0.0" "0.1.0" "0.2.0" "0.4.0" "0.5.0" "0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.view_packed_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_packed
  with "0.1.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.view_node_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node
  with "0.0.0" "0.1.0"
