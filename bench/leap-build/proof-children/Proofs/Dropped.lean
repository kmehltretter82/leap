import Proofs.Tools
/-! A definition replays a module use that the proof before it has, which may still run. -/

theorem uses_options : True := by
  pause 300
  use_module Init.Data.Option.Basic
  trivial

def replays_options : Nat := by
  replay_use Init.Data.Option.Basic
  exact 0
