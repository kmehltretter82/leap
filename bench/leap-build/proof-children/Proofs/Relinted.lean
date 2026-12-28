import Proofs.Tools
/-! The first proof asks the kernel and so comes back. The module lints the ones after it itself, for which it runs them
again, while later ones are open. -/

theorem asks : 12345 * 54321 = 670592745 := by
  pause 400
  decide +kernel

theorem linted_again (n : Nat) (h : n = 2) : n + 0 = 2 := by
  pause 100
  simp only [Nat.add_zero]
  exact h

theorem later (a b c : Nat) : a + (b + c) = a + b + c ∧ True := by
  pause 200
  simp only [← Nat.add_assoc]
  decide

theorem last (a b : Nat) (h : a = b) : b = a := by
  pause 200
  omega
