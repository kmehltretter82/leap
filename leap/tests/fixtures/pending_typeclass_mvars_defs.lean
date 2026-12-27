import Lean

open Lean Elab Term Meta

namespace PendingTCSync

class SIdx (SI : Type _) where
  zero : SI

instance : SIdx Nat := ⟨0⟩

class OFE {SI : Type _} [SIdx SI] (α : Type _) where
  dist : SI → α → α → Prop

class HasValidN {SI : Type _} [SIdx SI] (α : Type _) where
  ValidN : SI → α → Prop

class ORA {SI : Type _} [SIdx SI] (α : Type _) extends OFE (SI := SI) α, HasValidN (SI := SI) α

structure OFEHom {SI : Type _} [SIdx SI] (α β : Type _) [OFE (SI := SI) α] [OFE (SI := SI) β] where
  f : α → β

structure CMRAHom {SI : Type _} [SIdx SI] (α β : Type _)
    [OFE (SI := SI) α] [HasValidN (SI := SI) α]
    [OFE (SI := SI) β] [HasValidN (SI := SI) β]
    extends toHom : OFEHom (SI := SI) α β

structure ORAHom {SI : Type _} [SIdx SI] (α β : Type _)
    [ORA (SI := SI) α] [ORA (SI := SI) β]
    extends toCMRAHom : CMRAHom (SI := SI) α β

abbrev OFunctorPre {SI : Type _} [SIdx SI] :=
  (α β : Type) → [OFE (SI := SI) α] → [OFE (SI := SI) β] → Type

class RFunctor {SI : Type _} [SIdx SI] (F : OFunctorPre (SI := SI)) where
  [cmra [OFE (SI := SI) α] [OFE (SI := SI) β] : ORA (SI := SI) (F α β)]
  map [OFE (SI := SI) α₁] [OFE (SI := SI) α₂] [OFE (SI := SI) β₁] [OFE (SI := SI) β₂] :
    OFEHom (SI := SI) α₂ α₁ → OFEHom (SI := SI) β₁ β₂ →
    ORAHom (SI := SI) (F α₁ β₁) (F α₂ β₂)

attribute [reducible, instance] RFunctor.cmra

class MyMap (H : Type → Type) (K : outParam Type) where
  dummy : Nat

instance [MyMap H K] {SI : Type _} [SIdx SI] [OFE (SI := SI) α] : OFE (SI := SI) (H α) :=
  ⟨fun _ _ _ => True⟩

axiom mapO (H : Type → Type) {K : Type} [MyMap H K] {SI : Type _} [SIdx SI]
    {α β : Type} [OFE (SI := SI) α] [OFE (SI := SI) β]
    (g : OFEHom (SI := SI) α β) : OFEHom (SI := SI) (H α) (H β)

instance : HasValidN (SI := Nat) Nat := ⟨fun _ _ => True⟩

def HeapR (K : Type) {SI : Type _} [SIdx SI] (V : Type) (H : Type → Type)
    [MyMap H K] [ORA (SI := SI) V] (_ : H V) : Prop := True

def needValid {SI : Type _} [SIdx SI] {α : Type} [HasValidN (SI := SI) α] : Nat := 0

/-- Mirrors Iris's `Iris.StepIndex.fillStepIndex`: scans `(← get).pendingMVars` for typeclass
metavariables mentioning an unsolved `SI` metavariable and fills them with `Nat`. -/
def fillStepIndexNat : TermElabM Unit := do
  let pending := (← get).pendingMVars
  let mut indices : Array Expr := #[]
  for m in pending do
    let some s ← getSyntheticMVarDecl? m | continue
    unless s.kind matches .typeClass .. do continue
    let type ← instantiateMVars (← m.getDecl).type
    let fn := type.getAppFn
    if fn.isConstOf ``SIdx || fn.isConstOf ``OFE || fn.isConstOf ``HasValidN ||
       fn.isConstOf ``ORA || fn.isConstOf ``RFunctor then
      if type.getAppNumArgs > 0 then
        indices := indices.push (type.getArg! 0)
  for a in indices do
    if (← instantiateMVars a).isMVar then
      discard <| isDefEq a (mkConst ``Nat)

namespace ScopedSI

@[scoped term_elab app]
def elabSIApp : TermElab := fun stx expectedType? => do
  let e ← elabApp stx expectedType?
  fillStepIndexNat
  return e

@[scoped term_elab proj]
def elabSIProj : TermElab := fun stx expectedType? => do
  let e ← elabProj stx expectedType?
  fillStepIndexNat
  return e

end ScopedSI

elab "check_pending_after_elab% " t:term : term => do
  let e ← elabTerm t none
  let mut tcCount := 0
  for m in (← get).pendingMVars do
    if let some s ← getSyntheticMVarDecl? m then
      if s.kind matches .typeClass .. then
        tcCount := tcCount + 1
  logInfo m!"after_elab: tcCount={tcCount}"
  fillStepIndexNat
  return e

elab "check_pending_after_synth%" : term => do
  let si ← mkFreshExprMVar (some (mkSort 1))
  let sidxInst ← mkFreshExprMVar (some (mkApp (mkConst ``SIdx [Level.zero]) si)) (kind := .synthetic)
  registerSyntheticMVar (← getRef) sidxInst.mvarId! (.typeClass none)
  let α ← mkFreshExprMVar (some (mkSort 1))
  let validInst ← mkFreshExprMVar (some (mkApp3 (mkConst ``HasValidN [Level.zero, Level.zero]) si sidxInst α)) (kind := .synthetic)
  registerSyntheticMVar (← getRef) validInst.mvarId! (.typeClass none)
  let before := (← get).pendingMVars.length
  synthesizeSyntheticMVars (postpone := .yes)
  let after := (← get).pendingMVars.length
  let inMap := (← get).syntheticMVars.contains validInst.mvarId!
  logInfo m!"after_synth: before={before} after={after} inMap={inMap}"
  discard <| isDefEq si (mkConst ``Nat)
  discard <| isDefEq α (mkConst ``Nat)
  synthesizeSyntheticMVars (postpone := .yes)
  let _ := validInst
  return mkNatLit 0

elab "check_with_synth_isolation% " t:term : term => do
  let _ ← elabTerm t none
  let outerBefore := (← get).pendingMVars.length
  let innerAfter ← withSynthesize (postpone := .yes) do
    synthesizeSyntheticMVars (postpone := .yes)
    return (← get).pendingMVars.length
  let outerAfter := (← get).pendingMVars.length
  logInfo m!"with_synth: outerBefore={outerBefore} innerAfter={innerAfter} outerAfter={outerAfter}"
  fillStepIndexNat
  return mkNatLit 0

end PendingTCSync
