import Proofs.Tools
/-! Messages keep their order and places. -/
set_option linter.unusedVariables true

theorem warns (n : Nat) (unused : n = n) : True := by
  pause 400
  trace "first"
  trivial

theorem unfinished : 1 = 2 := by
  pause 200
  sorry

theorem uses_unfinished : 1 = 2 := by
  pause 200
  exact unfinished

#print axioms uses_unfinished
#guard_msgs in
theorem guarded : True := by
  pause 200
  trivial
