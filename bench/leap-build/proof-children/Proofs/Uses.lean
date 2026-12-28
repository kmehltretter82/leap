import Proofs.Tools
/-! A replay keeps a module use only if an earlier proof has the same one, which a child doesn't know yet. -/

theorem uses_lists : True := by
  pause 300
  use_module Init.Data.List.Basic
  trivial

theorem replays_lists : True := by
  pause 300
  replay_use Init.Data.List.Basic
  trivial

theorem replays_arrays : True := by
  pause 300
  replay_use Init.Data.Array.Basic
  trivial

theorem uses_arrays : True := by
  pause 300
  use_module Init.Data.Array.Basic
  trivial
