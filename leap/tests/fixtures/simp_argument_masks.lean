import Lean
/-! A tactic that records two masks of its `simp` call's arguments. -/
open Lean Elab Tactic

elab "masks " first:num second:num t:tactic : tactic => do
  pushUnusedSimpArgsInfo t (.replicate first.getNat true)
  pushUnusedSimpArgsInfo t (.replicate second.getNat true)
  evalTactic (← `(tactic| trivial))

example : True := by masks 1 1 simp [Nat.add_zero]
example : True := by masks 1 2 simp [Nat.add_zero]
