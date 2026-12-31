module

/-!
Behavioral checks preserved from `elab/dsimpMistypedInstances.lean` (omitting line 263's
stock `#17207` failure expectation) and `elab/diagnostics.lean` (its `rfl` proofs).
-/

set_option linter.all false
set_option backward.isDefEq.preventMistypedInstances true
set_option backward.dsimp.preventMistypedInstances true

class X (n : Nat)
@[implicit_reducible] def natZero := 0
instance instXNatZero : X natZero where
theorem natZero_def : natZero = 0 := rfl
def g (m : Nat) [X m] : Nat := m + 1
theorem g_eq {m} [X m] : g m = m + 1 := by simp [g]

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  g 0
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

class Y (n : Nat)
@[implicit_reducible] def natZeroY := 0
instance instYNatZeroY : Y natZeroY where
instance instY0 : Y 0 where
theorem natZeroY_def : natZeroY = 0 := rfl
def gY (m : Nat) [Y m] : Nat := m + 1
theorem gY_eq {m} [Y m] : gY m = m + 1 := by simp [gY]

#guard_msgs in
example : gY natZeroY = 1 := by
  dsimp only [natZeroY_def]
  guard_target =ₛ @gY 0 instYNatZeroY = 1
  rfl

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/--
warning: `tolerate_mistyped_instances` is a backward compatibility feature and will be removed in the future

Note: This linter can be disabled with `set_option linter.deprecated.tolerateMistypedInstances false`
-/
#guard_msgs in
set_option linter.deprecated.tolerateMistypedInstances true in
@[tolerate_mistyped_instances]
class Z (n : Nat)

@[implicit_reducible] def natZeroZ := 0
instance instZNatZeroZ : Z natZeroZ where
theorem natZeroZ_def : natZeroZ = 0 := rfl
def gZ (m : Nat) [Z m] : Nat := m + 1
theorem gZ_eq {m} [Z m] : gZ m = m + 1 := by simp [gZ]

#guard_msgs in
example : gZ natZeroZ = 1 := by
  simp only [natZeroZ_def, gZ_eq]

section
attribute [local tolerate_mistyped_instances] X

#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]
end

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  g 0
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-- error: invalid `tolerate_mistyped_instances`, `Nat.add` is not a class -/
#guard_msgs in
attribute [tolerate_mistyped_instances] Nat.add

class P (n : Nat) : Prop
@[implicit_reducible] def natZeroP := 0
instance instPNatZeroP : P natZeroP where
theorem natZeroP_def : natZeroP = 0 := rfl
def gP (m : Nat) [P m] : Nat := m + 1
theorem gP_eq {m} [P m] : gP m = m + 1 := by simp [gP]

#guard_msgs in
example : gP natZeroP = 1 := by
  simp only [natZeroP_def, gP_eq]

abbrev MyProp := Prop
class PA (n : Nat) : MyProp
instance instPANatZeroP : PA natZeroP where
def gPA (m : Nat) [PA m] : Nat := m + 1
theorem gPA_eq {m} [PA m] : gPA m = m + 1 := by simp [gPA]

/-- trace: ⊢ gPA 0 = 1 -/
#guard_msgs in
example : gPA natZeroP = 1 := by
  dsimp only [natZeroP_def]
  trace_state
  rfl

#guard_msgs in
example : gPA natZeroP = 1 := by
  simp only [natZeroP_def, gPA_eq]

/--
error: unsolved goals
⊢ g 0 = 1
-/
#guard_msgs in
set_option backward.dsimp.preventMistypedInstances false in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

opaque PX {α : Type} : α → Prop

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example (h : PX (@g natZero instXNatZero, fun [X 0] => @g 0 instXNatZero)) :
    PX (@g natZero instXNatZero, fun [X 0] => @g natZero instXNatZero) := by
  dsimp only [natZero_def]
  guard_target =ₛ PX (@g natZero instXNatZero, fun [X 0] => @g 0 instXNatZero)
  exact h

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example (h : PX (fun [X 0] => @g 0 instXNatZero, @g natZero instXNatZero)) :
    PX (fun [X 0] => @g natZero instXNatZero, @g natZero instXNatZero) := by
  dsimp only [natZero_def]
  guard_target =ₛ PX (fun [X 0] => @g 0 instXNatZero, @g natZero instXNatZero)
  exact h

/-! ## `diagnostics` (`rfl` examples) -/

opaque q439 : Nat → Nat
def f439 (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | x + 1 => q439 (f439 x)

example : f439 (x + 5) = q439 (q439 (q439 (q439 (q439 (f439 x))))) := rfl
example : f439 (x + 5) = q439 (q439 (q439 (q439 (q439 (f439 x))))) := by rfl
