import Proofs.Tools
/-! The first proof ends last. Both ask for the same equation lemmas and splitter. -/

def f : Nat → Nat
  | 0 => 1
  | 1 => 5
  | n + 2 => f n + 1

def g (n : Nat) : Nat := match n with | 0 => 1 | 1 => 2 | _ => 3

theorem late (n : Nat) : f (n + 2) = f n + 1 ∧ g n ≤ 3 := by
  pause 500
  constructor
  · simp [f]
  · unfold g; split <;> decide

theorem early (n : Nat) : f (n + 2) = f n + 1 ∧ 1 ≤ g n := by
  pause 150
  constructor
  · simp [f]
  · unfold g; split <;> decide

theorem uses (n : Nat) : f (n + 2) = f n + 1 ∧ 1 ≤ g n ∧ g n ≤ 3 := by
  pause 300
  exact ⟨(late n).1, (early n).2, (late n).2⟩

#print axioms uses
#check @g.match_1.splitter
