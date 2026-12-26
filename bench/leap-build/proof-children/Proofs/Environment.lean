import Proofs.Tools
/-! An environment from before a proof comes back, and a name is declared again in it. -/

theorem before : True := by
  pause 200
  trivial

save_env

theorem twice : 1 = 1 := by
  pause 400
  rfl

#check twice
restore_env
#has twice

theorem twice : 2 = 2 := by
  pause 200
  rfl

#check twice
#print axioms twice

theorem after : True ∧ 2 = 2 := by
  pause 200
  exact ⟨before, twice⟩
