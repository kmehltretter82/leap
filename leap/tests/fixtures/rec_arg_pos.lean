import Lean

/-! The position of a structural recursion's argument (`structuralRecArgPosExt`), for Lean code of the module. -/

open Lean Meta

def merge : Nat → Nat → Nat
  | 0, y => y
  | x + 1, y + 1 => merge (x - 2) y
  | _ + 1, 0 => 0

mutual
def evens : List Nat → List Nat
  | [] => []
  | x :: xs => x :: odds xs
def odds : List Nat → List Nat
  | [] => []
  | _ :: xs => evens xs
end

/-- Lean's own `isDefEq` on `merge 0 y` and `y`: the recursion is on `y`, so they differ. -/
def differs : MetaM Bool :=
  withLocalDeclD `y (mkConst ``Nat) fun y => return !(← isDefEq (mkApp2 (mkConst ``merge) (toExpr 0) y) y)

/-- info: some (1), some (0), some (0), none, true -/
#guard_msgs in
run_meta
  logInfo m!"{← getStructuralRecArgPos? ``merge}, {← getStructuralRecArgPos? ``evens}, {← getStructuralRecArgPos? ``odds}, {← getStructuralRecArgPos? ``differs}, {← differs}"
