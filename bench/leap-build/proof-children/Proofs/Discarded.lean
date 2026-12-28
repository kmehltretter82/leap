import Proofs.Tools
/-! An `example` makes an equation lemma that leaves with it. The first proof makes it again, and the later ones, which
take it from there, number their own lemmas after it. -/

def shifted (n : Nat) : Nat := n + 1 + 2

example (n : Nat) : shifted n = n + (1 + 2) := by simp only [shifted, ← Nat.add_assoc]

theorem shifted_eq (n : Nat) : shifted n = n + 1 + 2 := by
  pause 100
  simp only [shifted]

run_cmd IO.sleep 600
run_cmd IO.sleep 100

theorem shifted_assoc (n : Nat) : shifted n = n + (1 + 2) := by
  pause 100
  simp only [shifted, ← Nat.add_assoc]

theorem shifted_again (n : Nat) : shifted n + 0 = n + (1 + 2) := by
  pause 100
  simp only [shifted, ← Nat.add_assoc, Nat.add_zero]
