module
public import Proofs.Hidden
import all Proofs.Hidden
/-! Realizes the function's induction principle, where importers do not see it. -/
public section
theorem total_comm (n a : Nat) : total n a = a + n := by
  fun_induction total n a <;> omega
