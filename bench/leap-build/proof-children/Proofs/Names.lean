import Proofs.Tools
/-! Commands that look for what an unfinished proof declares, and names below it. -/

theorem outer (a b : Nat) (h : a = b) : b = a := by
  pause 400
  have aux : ∀ x : Nat, x + 0 = x := by intro x; rfl
  match a, b, h with
  | x, _, rfl => exact (aux x).symm.trans (aux x)

theorem outer.inner : True := by
  pause 200
  trivial

#has outer
#has outer.match_1_1
#has outer._proof_1
#has outer._proof_1_1
#has outer.inner
open outer in
#check inner

namespace outer
theorem last : 1 + 1 = 2 := by
  pause 200
  decide
end outer
