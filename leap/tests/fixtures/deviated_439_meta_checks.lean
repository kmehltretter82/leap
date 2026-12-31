module
import Lean
public import Lean.Meta.WHNF
import all Lean.Meta.WHNF

/-!
Behavioral checks preserved from Lean 4.39 tests excused in `bench/lean-tests/deviations.tsv`
for stock-internal cache inspection, `.olean` region paths, or unchecked `partial`/`unsafe` bodies.
-/

open Lean Meta

/-! ## `kernelBinderSharing` (safe definitions) -/

axiom fromFin439 : Fin 54795 → Nat

run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let x := mkBVar 0
  let y := mkBVar 1
  let eq := mkApp (mkConst ``Eq [1]) nat
  let refl := mkApp (mkConst ``Eq.refl [1]) nat
  let check (type value : Expr) := env.addDeclCore 0 0 (.defnDecl {
    name := `testSharing439, levelParams := [], type, value, hints := .opaque, safety := .safe }) none
  let pi2 := fun e => mkForall `x .default nat (mkForall `y .default nat e)
  let lam2 := fun e => mkLambda `a .default nat (mkLambda `b .default nat e)
  let proof := lam2 (mkApp refl y)
  discard <| ofExceptKernelException (check (pi2 (mkApp2 eq y y)) proof)
  let .error (.declTypeMismatch ..) := check (pi2 (mkApp2 eq y x)) proof
    | throwError "confused the two Nat binders"
  let fin := fun n => mkApp (mkConst ``Fin) (mkRawNatLit n)
  let fn := fun d => mkForall `x .default d nat
  let val := fun d => mkLambda `x .default d (mkApp (mkConst ``fromFin439) x)
  let siblings := mkLet `f (fn (fin 54795)) (val (fin 54795)) (val (fin 229944))
  let .error (.appTypeMismatch ..) := check (fn (fin 229944)) siblings
    | throwError "reused an application checked at a different domain"
  let bad := mkLambda `current .implicit nat (mkApp (mkConst ``Bool.not) x)
  let .error (.appTypeMismatch _ lctx app ..) := check (fn nat) bad
    | throwError "expected an application type mismatch"
  let localDecl := lctx.getFVar! app.appArg!
  unless localDecl.userName == `current && localDecl.binderInfo == .implicit do
    throwError "reported the binder from the declaration type"
  let inner := mkLambda `h .default (mkApp2 eq y y) x
  let underBool := mkLambda `n .default nat (mkLambda `b .default (mkConst ``Bool) inner)
  let result := mkForall `h .default (mkApp2 eq y y) (mkApp2 eq (mkBVar 2) (mkBVar 2))
  let ty := mkForall `n .default nat (mkForall `b .default (mkConst ``Bool) result)
  discard <| ofExceptKernelException (check ty underBool)
  let assertion := mkApp (mkLambda `h .default (mkApp2 eq x zero) zero) (mkApp refl zero)
  let block := fun v nondep => mkLet `x nat v assertion nondep
  for bad in [block (mkRawNatLit 1) false, block zero true] do
    let .error (.appTypeMismatch ..) := check nat (mkLet `ok nat (block zero false) bad)
      | throwError "reused a result across incompatible local definitions"

/-! ## `kernelAppSpine` (dependent application spine typing & error prefixes) -/

axiom dep439 (α β : Type) (x : α) (y : β) (h : x = x) : α
def Tail439 (α : Type) (x : α) := (y : α) → x = y → α
axiom delayed439 (α : Type) (x : α) : Tail439 α x

run_meta do
  let env ← getEnv
  let check (e expected : Expr) := do
    let actual ← ofExceptKernelException (Kernel.check env {} e)
    unless actual == expected do
      throwError "unexpected type for {e}, got {actual}, expected {expected}"
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  let t := mkConst ``Bool.true
  let eq := mkApp (mkConst ``Eq [1]) nat
  let refl := mkApp2 (mkConst ``Eq.refl [1]) nat zero
  let eq00 := mkApp2 eq zero zero
  let f := mkApp3 (mkConst ``dep439) nat bool zero
  let last := mkForall `h .default eq00 nat
  check f (mkForall `y .default bool last)
  check (mkApp2 f t refl) nat
  let eager := mkApp2 (mkConst ``eagerReduce [0]) eq00 refl
  check (mkApp2 f t eager) nat
  check (mkApp2 eq (mkApp2 f t refl) (mkApp2 f (mkConst ``Bool.false) refl)) (mkSort 0)
  match Kernel.check env {} (mkApp5 (mkConst ``dep439) nat bool zero one refl) with
  | .error (.appTypeMismatch _ _ app ft atype) =>
    unless app == mkApp f one && ft == mkForall `y .default bool last && atype == nat do
      throwError "wrong application mismatch at {app} with types {ft} and {atype}"
  | _ => throwError "expected a mismatch at the fourth argument"
  let g := mkApp2 (mkConst ``delayed439) nat zero
  check g (mkApp2 (mkConst ``Tail439) nat zero)
  check (mkApp g zero) last
  check (mkApp4 (mkConst ``delayed439) nat zero zero refl) nat
  match Kernel.check env {} (mkApp4 (mkConst ``delayed439) nat zero one refl) with
  | .error (.appTypeMismatch _ _ app ft atype) =>
    unless app == mkApp2 g one refl && ft == mkForall `h .default (mkApp2 eq zero one) nat &&
        atype == eq00 do
      throwError "wrong mismatch after reduction at {app} with types {ft} and {atype}"
  | _ => throwError "expected a mismatch after reducing the function type"
  match Kernel.check env {} (mkApp4 g zero refl one zero) with
  | .error (.funExpected _ _ app) =>
    unless app == mkApp3 g zero refl one do throwError "wrong prefix {app}"
  | _ => throwError "expected an error at the first extra argument"
  let add := mkConst ``Nat.add
  let addType ← ofExceptKernelException (Kernel.check env {} add)
  check (mkApp4 (mkConst ``id [1]) addType add zero one) nat

/-! ## `importedModuleParts` (`importModules` API across `OLeanLevel` and `importAll`) -/

#eval show IO Unit from do
  let plain : Import := { module := `Init.Prelude }
  let full := { plain with importAll := true }
  for (imports, level) in [
    (#[plain], OLeanLevel.exported),
    (#[plain], OLeanLevel.server),
    (#[plain], OLeanLevel.private),
    (#[plain, full], OLeanLevel.exported),
    (#[plain, full], OLeanLevel.server),
    (#[full, plain], OLeanLevel.exported)
  ] do
    let env ← importModules imports {} (level := level)
    unless (env.find? `Nat).isSome do
      throw <| IO.userError "missing imported declaration"

/-! ## `checkpointDefEq` (postponed universe constraints & native synth cache survival) -/

private def postpone439 (u : Level) : MetaM Bool := do
  isLevelDefEqAux (mkLevelMax u (← mkFreshLevelMVar)) u

private def pending439 : MetaM (Array Level) := do
  return (← getPostponed).toArray.map (·.rhs)

run_meta do
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  guard (← checkpointDefEq do
    guard (← postpone439 u)
    guard (← checkpointDefEq do
      guard (← pending439).isEmpty
      postpone439 v)
    guard ((← pending439) == #[u, v])
    return true)
  guard ((← pending439) == #[u, v])
  guard (!(← checkpointDefEq do
    guard (← pending439).isEmpty
    guard (← postpone439 u)
    return false))
  guard ((← pending439) == #[u, v])
  setPostponed {}

/-- trace: [Meta.synthInstance.cache] cached: Inhabited Nat -/
#guard_msgs in
run_meta do
  let before ← Meta.saveState
  addDecl <| .defnDecl {
    name := `checkpointMarker439, levelParams := [], type := mkSort 1, value := mkConst ``Nat,
    hints := .regular 0, safety := .safe }
  resetSynthInstanceCache
  let q := mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)
  discard <| synthInstance q
  guard (!(← checkpointDefEq do
    before.restore
    return false))
  withOptions (·.setBool `trace.Meta.synthInstance.cache true) do
    discard <| synthInstance q

/-! ## `whnfConstApp` (reduction, heartbeat bound, transparency, primitive reduction) -/

run_meta do
  resetCache
  let nat := mkConst ``Nat
  let succ := mkApp (mkConst ``Nat.succ) (mkRawNatLit 1)
  let someNat := mkApp2 (mkConst ``Option.some [0]) nat succ
  for e in [nat, mkApp (mkConst ``Option [0]) nat, someNat] do
    guard ((← whnf e) == e)
  guard ((← whnf succ) == mkRawNatLit 2)

run_meta do
  withLocalDeclD `α (mkSort 1) fun α => do
    let e := mkApp (mkConst ``List [0]) α
    guard ((← whnf e) == e)
    let start ← IO.getNumHeartbeats
    for _ in [:1000] do
      guard ((← whnf e) == e)
    if (← IO.getNumHeartbeats) - start > 7000 then
      throwError "unexpected work reducing an inductive application"

run_meta do
  let nat := mkConst ``Nat
  let succ := mkConst ``Nat.succ
  let idFn := mkApp (mkConst ``id [1]) (← mkArrow nat nat)
  withLocalDeclD `n nat fun n => do
    for arg in [n, mkRawNatLit 1] do
      let e := mkApp2 idFn succ arg
      let s := mkApp succ arg
      guard ((← whnfCore e) == e)
      guard ((← withTransparency .none <| whnf e) == e)
      guard ((← whnf e) == (if arg.isFVar then s else mkRawNatLit 2))
      guard ((← withCanUnfoldPred (fun _ _ => pure false) <| whnf e) == e)

run_meta do
  resetCache
  let n : Nat := 2^128
  let e := mkApp2 (mkConst ``Nat.add) (mkRawNatLit n) (mkRawNatLit (n + 1))
  guard ((← whnfCore e) == e)
  withTransparency .none do
    guard ((← whnf e) == mkRawNatLit (2 * n + 1))

run_meta do
  resetCache
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    let e := mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) a b
    guard ((← whnfCore e) == e)
    withTransparency .instances do
      guard (!(← canUnfold (← getConstInfo ``LE.le)))
      guard ((← whnf e) == mkApp2 (mkConst ``Nat.LE) a b)

/-! ## `whnfNoIotaCache` (stuck recursor, `D.rec` rollback, exporting axiom diagnostics) -/

run_meta do
  let nat := mkConst ``Nat
  let one := mkRawNatLit 1
  let add := mkApp (mkConst ``Nat.add) one
  resetCache
  for e in [add, mkApp (mkConst ``Nat.succ) one, mkApp (mkConst ``List [.zero]) nat] do
    guard ((← whnfCore e) == e)
  let sum := mkApp add one
  guard ((← whnfCore sum) == sum)
  guard ((← whnf sum) == mkRawNatLit 2)
  let m ← mkFreshExprMVar nat
  let motive := mkLambda `n .default nat nat
  let succ := mkLambda `n .default nat (mkBVar 0)
  let e := mkApp4 (mkConst ``Nat.casesOn [.succ .zero]) motive m one succ
  discard <| whnfCore e
  m.mvarId!.assign (mkConst ``Nat.zero)
  guard ((← whnfCore e) == one)

run_meta do
  let nat := mkConst ``Nat
  let seven := mkRawNatLit 7
  let saved ← Meta.saveState
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `D439.rec [] (← mkArrow nat nat) id .abbrev)
  let e := mkApp (mkConst `D439.rec) seven
  guard ((← whnfCore e) == e)
  saved.restore
  let d := mkConst `D439
  addDecl <| .inductDecl [] 0 [{
    name := `D439, type := mkSort 1, ctors := [{ name := `D439.mk, type := d }]
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false,
    hasLargeElim := true }] false
  let motive := mkLambda `_ .default d nat
  let e := mkApp3 (mkConst `D439.rec [1]) motive seven (mkConst `D439.mk)
  unless (← whnfCore e) == seven do
    throwError "D439.rec failed to reduce after rollback"

run_meta do
  let name := ``Meta.isAuxDef
  let e := mkApp (mkConst name) (toExpr ``Nat)
  withOptions (diagnostics.set · true) do
    withExporting do
      let some (.axiomInfo _) := (← getEnv).find? name | throwError "expected an axiom"
      let saved ← Meta.saveState
      modifyEnv (·.setExporting false)
      let privateEnv ← getEnv
      let some (.defnInfo _) := privateEnv.find? name | throwError "expected a definition"
      discard <| whnfCore e
      saved.restore
      discard <| whnfCore (mkApp (mkConst ``Nat.succ) (mkRawNatLit 1))
      resetUnfoldAxiom
      for _ in [:2] do
        guard ((← whnfCore e) == e)
      guard ((← get).diag.unfoldAxiomCounter.find? name == some 2)

/-! ## `whnfOpenCache` (open-term reuse, heartbeat bound, rollback, zeta tracking, Qq foreign fvar) -/

private def unwrap439 (n : Nat) := n
private def first439 (x _ : Nat) := x
private abbrev ClassFor439 (_ : Nat) := Inhabited Nat

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let e := Nat.iterate (mkApp (mkConst ``unwrap439)) 8 x
    guard ((← whnf e) == x)
    let deeper := mkApp (mkConst ``unwrap439) e
    guard ((← whnf deeper) == x)
    withLocalDeclD `y (mkConst ``Nat) fun _ => do
      guard ((← whnf e) == x)
    let start ← IO.getNumHeartbeats
    for _ in [:100] do
      guard ((← whnf e) == x)
    if (← IO.getNumHeartbeats) - start > 3000 then
      throwError "unexpected work repeating a reduction in the same context"
    guard ((← withReducible <| whnf e) == e)
    guard ((← withCanUnfoldPred (fun _ _ => pure false) <| whnf e) == e)
    guard ((← whnf e) == x)

run_meta do
  let nat := mkConst ``Nat
  let m ← mkFreshExprMVar nat
  withLetDecl `x nat m fun x => do
    let e := mkApp (mkConst ``unwrap439) x
    guard ((← whnf e) == m)
    let saved ← Meta.saveState
    m.mvarId!.assign (mkRawNatLit 1)
    guard ((← whnf e) == mkRawNatLit 1)
    saved.restore
    m.mvarId!.assign (mkRawNatLit 2)
    guard ((← whnf e) == mkRawNatLit 2)
    withTrackingZetaDelta do
      guard ((← whnf e) == mkRawNatLit 2)
      guard ((← getZetaDeltaFVarIds).contains x.fvarId!)

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let e := mkApp2 (mkConst ``first439) x (← mkFreshExprMVar nat)
    guard ((← whnf e) == x)
  let type ← mkFreshExprMVar (mkSort 1)
  type.mvarId!.assign nat
  withLocalDeclD `x type fun x => do
    let e := mkApp (mkConst ``unwrap439) x
    guard (!e.hasMVar)
    guard ((← whnf e) == x)

run_meta do
  let type := mkApp (mkConst ``ClassFor439) (mkFVar (← mkFreshFVarId))
  guard ((← isClass? type) == some ``Inhabited)

run_meta do
  let nat := mkConst ``Nat
  let lctx ← getLCtx
  withLocalDeclD `x nat fun x => do
    let e := mkApp (mkConst ``unwrap439) x
    guard ((← whnf e) == x)
    let other := lctx.mkLetDecl x.fvarId! `x nat (mkRawNatLit 7)
    withFreshCache <| withLCtx other #[] do
      guard ((← whnf e) == mkRawNatLit 7)
    guard ((← whnf e) == x)
