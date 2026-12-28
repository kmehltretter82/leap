import Lean
/-! `Environment.replayConsts`, with which Aesop carries what a search did to the environment it ends in, keeps a module
use only if the module has it by then, from an earlier proof. -/
open Lean Elab Tactic

elab "use_module " n:ident : tactic => recordExtraModUse n.getId false

/-- Record a module use, go back to the environment before it, and replay what that changed, as Aesop does. -/
elab "replay_use " n:ident : tactic => do
  let old ← getEnv
  recordExtraModUse n.getId false
  setEnv (← old.replayConsts old (← getEnv) (skipExisting := true))

theorem first : True := by
  use_module Init.Data.List.Basic
  trivial

theorem second : True := by
  replay_use Init.Data.List.Basic
  replay_use Init.Data.Nat.Basic
  trivial

/-- A use that only a later proof has doesn't count. -/
theorem third : True := by
  replay_use Init.Data.Array.Basic
  trivial

theorem fourth : True := by
  use_module Init.Data.Array.Basic
  trivial

/-- On the main branch too. -/
def fifth : Nat := by
  replay_use Init.Data.Array.Basic
  replay_use Init.Data.Option.Basic
  exact 0
