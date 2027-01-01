import Lean
/-! Declarations that the kernel refuses, made by elaborators that return a wrong term: each has an error, and what uses it afterwards finds what
stock Lean leaves of it. -/
open Lean Elab Command Term
elab "freshHole%" : term <= expected => Meta.mkFreshExprMVar expected
elab "freshApp%" : term <= expected => Meta.withLocalDeclD `tmp expected fun x =>
  return mkApp2 (mkConst ``id [.one]) expected x
elab "wrong%" : term => return mkApp2 (mkConst ``id [.one]) (mkConst ``Nat) (mkConst ``Bool.true)

-- Default values of structures.
structure OpenDefault where
  y : Nat := freshApp%
#check Bool
#print axioms OpenDefault.y._default
structure WrongDefault where
  y : Nat := wrong%
#check Bool
structure HoleDefault where
  y : Nat := freshHole%
  z : Nat := 1
class OpenClass where
  y : Nat := freshApp%
structure OpenChild extends HoleDefault where
  y := freshApp%
-- Beside another error of the command.
structure TwoErrors where
  y : Nat := freshApp%
  z : Nat := "a"
#check Bool

-- What the environment has in the place of a refused definition.
def kindOf (n : Name) : CommandElabM Unit := do
  let some i := (← getEnv).constants.find? n | logInfo m!"{n} is absent"
  logInfo m!"{n}: axiom {i.isAxiom}, sorry {i.type.isAppOf ``sorryAx}"
opaque openOpaque : Nat := freshApp%
run_cmd kindOf `openOpaque
opaque holeOpaque : Nat := freshHole%
run_cmd kindOf `holeOpaque
def openDef : Nat := freshApp%
run_cmd kindOf `openDef

-- Mutual blocks.
mutual
  unsafe def unsafeOpen (n : Nat) : Nat := if n = 0 then freshApp% else unsafeSibling (n - 1)
  unsafe def unsafeSibling (n : Nat) : Nat := if n = 0 then 0 else unsafeOpen (n - 1)
end
#check unsafeSibling
#guard_msgs (drop error) in
mutual
  def safeOpen (n : Nat) : PLift True := match n with | 0 => ⟨freshApp%⟩ | n + 1 => safeSibling n
  def safeSibling (n : Nat) : PLift True := match n with | 0 => safeOpen 0 | n + 1 => safeOpen n
end
#check safeSibling
#print axioms safeSibling
