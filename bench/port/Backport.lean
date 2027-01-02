import Lean

namespace Backport

-- #1879. Inside a constructor, a call to a sibling in the mutual group
-- must not cause the enclosing match to be marked for smart unfolding.
mutual
  def wrap (x : Nat) : Option Nat :=
    some (match x with
      | 0 => 0
      | n + 1 => step n)
  def step : Nat → Nat
    | 0 => 0
    | n + 1 => (wrap n).getD 0
end

theorem exposeMatch (x y : Nat) (h : wrap (x + 1) = some y)
    (p : Nat → Prop) (hp : p (step x)) : p y := by
  injection h with heq
  fail_if_success rw [heq] at hp
  rw [← heq]
  exact hp

-- #1741. A solution cached by the first search must keep its size when
-- reused inside the larger one. Both queries share a single declaration.
abbrev Tag := Bool × Bool
abbrev Item := (Tag ⊕ Tag ⊕ Bool) ⊕ (Tag × Fin 4)
set_option synthInstance.maxSize 127 in
def comparePairs (a b : Item) (x y : Item × Item) : Nat :=
  (if a = b then 1 else 0) + (if x = y then 1 else 0)

-- #1871 and #1875. Both shift counts exceed UInt64.
example : (37 : Nat) >>> 18446744073709551616 = 0 := by simp
example : (0 : Nat) <<< 18446744073709551616 = 0 := by simp

-- The native simplifier must restore erased rules when the command ends.
attribute [-simp] Int.not_le in
example (a b : Int) (h : ¬ a ≤ b) : (a ≤ b) = False := by
  simp
  exact h

example (a b : Int) (h : b < a) : (a ≤ b) = False := by
  simp
  exact h

-- #1827. The head's argument kinds depend on its environment, including
-- whether a previously ordinary type has since been marked as a class.
open Lean Meta Grind NormalizePattern in
def classify (n : Name) : MetaM (Array PatternArgKind) :=
  getPatternArgKinds (mkConst n) 3

structure Carrier (α : Type) where
  val : α

def pick (α : Type) (_ : Carrier α) (a : α) : α := a

open Lean Meta Grind NormalizePattern in
run_meta do
  let base ← getEnv
  let #[.typeFormer, .relevant, .relevant] ← classify ``pick
    | throwError "unexpected argument kinds before addClass"
  setEnv (← ofExcept (addClass base ``Carrier))
  let #[.typeFormer, .instImplicit, .relevant] ← classify ``pick
    | throwError "grind ignored the new class"
  setEnv base
  let #[.typeFormer, .relevant, .relevant] ← classify ``pick
    | throwError "grind retained a class after restoring the environment"

-- #1796. Exercise the tactic macros with a dependent result and branching.
theorem choose (p : Prop) [Decidable p] (x : Nat) :
    (fun n : Nat => if p then n + x else n + x) = fun n => n + x := by
  funext n
  by_cases h : p
  · simp [h]
  · simp [h]

-- Equation generation must yield a checked theorem, including after an import.
def predOrZero : Nat → Nat
  | 0 => 0
  | n + 1 => n

theorem predOrZero_succ (n : Nat) : predOrZero (n + 1) = n := by
  rw [predOrZero]

open Lean in
run_meta do
  let some (.thmInfo _) := (← getEnv).find? ``predOrZero.eq_2
    | throwError "expected an equation theorem for the successor case"
end Backport
