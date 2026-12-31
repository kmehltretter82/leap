import Lean

/-! An error names constants as the place where it is reported does, not as inside the `open … in` that it was thrown in. -/

namespace Leap.NamesAfterOpenIn

namespace Inner
theorem one : 1 = 1 := rfl
def two (n : Nat) : Nat := n
end Inner

/--
error: Type mismatch
  Inner.one
has type
  1 = 1
but is expected to have type
  p
-/
#guard_msgs in
theorem in_a_tactic (p : Prop) : p := by
  open Inner in exact one

/--
error: Type mismatch
  Inner.one
has type
  1 = 1
but is expected to have type
  p
-/
#guard_msgs in
theorem in_a_sequence (p q : Prop) (h : q) : p ∧ q := by
  constructor
  · open Inner in exact one
  · exact h

/--
error: Type mismatch
  Inner.one
has type
  1 = 1
but is expected to have type
  p
-/
#guard_msgs in
theorem in_a_term (p : Prop) : p := by
  exact open Inner in one

/--
error: Tactic `rfl` failed: The left-hand side
  Inner.two 1
is not definitionally equal to the right-hand side
  2

⊢ Inner.two 1 = 2
-/
#guard_msgs in
theorem goals : Inner.two 1 = 2 := by
  open Inner in rfl

-- Reported inside.
/--
error: Type mismatch
  one
has type
  1 = 1
but is expected to have type
  p
-/
#guard_msgs in
open Inner in
theorem in_a_command (p : Prop) : p := by
  exact one

/--
error: unsolved goals
⊢ Inner.two 1 = 2
-/
#guard_msgs in
theorem left_over : Inner.two 1 = 2 := by
  open Inner in skip

end Leap.NamesAfterOpenIn
