import Proofs.Tools
/-! A lemma that one proof realizes and discards, and a later proof keeps. -/

def pick (n : Nat) (h : 0 < n) : Nat := n - 1

theorem looks (n : Nat) (h : 0 < n + 0) : pick (n + 0) h = pick n h := by
  pause 100
  peek simp only [Nat.add_zero]
  rfl

theorem keeps (n : Nat) (h : 0 < n + 0) : pick (n + 0) h = pick n h := by
  pause 100
  simp only [Nat.add_zero]

#print axioms keeps
