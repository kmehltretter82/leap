/-! Doubling. -/

namespace Demo

def double (n : Nat) : Nat := n + n

theorem double_aux (n : Nat) : double n = 2 * n := by
  unfold double
  omega

private theorem helper (n : Nat) : double n % 2 = 0 := by
  rw [double_aux]
  exact Nat.mul_mod_right 2 n

/-- A double is even. -/
theorem double_even (n : Nat) : double n % 2 = 0 := helper n

theorem parity_loop : ∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1
  | 0 => Or.inl rfl
  | n + 1 => by
    have := parity_loop n
    omega

end Demo
