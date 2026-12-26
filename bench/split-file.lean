import Lean
set_option trace.extraModUses true
theorem a (x y : Nat) (h : x = y) : y = x := by grind
theorem b (x y : Nat) (h : x = y) : y = x := by grind
def f : Nat → Nat | 0 => 1 | n+1 => f n + 1
theorem c (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
theorem d (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
theorem e (p q : Prop) (h : p ∧ q) : q ∧ p := by grind
theorem g (p q : Prop) (h : p ∨ q) : q ∨ p := by grind
theorem k (xs : List Nat) (h : x ∈ xs) : x ∈ xs ++ [1] := by grind
theorem l (xs : List Nat) (h : x ∈ xs) : x ∈ xs ++ [1] := by grind
theorem m (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem n (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
