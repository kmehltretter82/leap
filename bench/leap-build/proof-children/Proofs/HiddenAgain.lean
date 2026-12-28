module
public import Proofs.Hidden
import all Proofs.Hidden
public import Proofs.HiddenFirst
/-! Realizes the same principle in a proof: this module has it too. -/
public section
theorem total_eq (n a : Nat) : total n a = n + a := by
  fun_induction total n a <;> omega
theorem le_total (n a : Nat) : a ≤ total n a := by
  fun_induction total n a <;> omega
