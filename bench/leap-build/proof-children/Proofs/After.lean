import Proofs.Tools
import Dependency
/-! Long proofs after a short one that stays in the module's process and realizes a lemma there. -/

def h : Nat → Nat
  | 0 => 1
  | n + 1 => h n + 1

theorem short (n : Nat) : h (n + 1) = h n + 1 := by simp [h]

theorem long (n : Nat) : h (n + 2) = h n + 2 := by
  pause 300
  simp [h]

theorem longer (n : Nat) : h (n + 3) = h n + 3 := by
  pause 300
  simp [h]

#check @h.eq_2
