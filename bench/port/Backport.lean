import Lean

namespace Backport

-- Lean 4.34's for and repeat syntax predates the decreasing clause. Test
-- both expansion of a multi-collection for and the loop body with a break.
def loopSum (xs : List (Nat × Nat)) (ys : List Nat) : Nat := Id.run do
  let mut total := 0
  for (x, y) in xs, z in ys do
    total := total + x * y + z
  repeat
    if total ≥ 20 then break
    total := total + 3
  return total

-- A repeat loop is partial, so run it through the evaluator.
run_meta do
  unless loopSum [(2, 3), (3, 2), (9, 9)] [1, 3] == 22 &&
         loopSum [] [1] == 21 && loopSum [(5, 6)] [1] == 31 do
    throwError "incorrect zip, loop body or break"

-- The inductive Decidable used by 4.34 has different eliminators. Exercise
-- both decisions and the operations whose equations depend on them.
example : decide (12 ≤ 11) = false ∧ decide (11 ≤ 12) = true := by decide
example : Nat.gcd 117 45 = 9 ∧ 117 / 9 = 13 ∧ 117 % 9 = 0 := by decide
example : (13 : Nat) &&& 6 = 4 ∧ (13 : Nat) ^^^ 6 = 11 := by decide

-- Use the 4.34 IR checker limits. An off-by-one here changes the maximum
-- layout accepted by the compiler.
run_meta do
  unless Lean.IR.Checker.getMaxCtorFields () == 256 &&
         Lean.IR.Checker.getMaxCtorScalarsSize () == 1024 do
    throwError "unexpected Lean 4.34 constructor limits"
  let cell ← IO.mkRef "first"
  cell.modify (· ++ "λ")
  let previous ← cell.swap "last"
  unless previous == "firstλ" && (← cell.get) == "last" do
    throwError "wrong reference contents after modify and swap"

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
