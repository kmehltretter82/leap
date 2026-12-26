import Lean
open Lean Meta Elab

-- 1. Stock `instantiateMVars` writes back normalized delayed pendings without re-checking
--    resolvability in the same call (`src/library/instantiate_mvars.cpp:734-746`):
--    the first call leaves `outer 7` unexpanded (`hasExprMVar = true`), and the second resolves it.
/-- info: after1:true after2:false eq:true res:Nat.succ 7 -/
#guard_msgs in
#eval show MetaM Unit from do
  let nat := Lean.mkConst ``Nat
  let f := Lean.mkConst ``Nat.succ
  withLocalDeclD `x nat fun x => do
    withLocalDeclD `y nat fun y => do
      let hole ← mkFreshExprMVar nat
      let inner ← mkFreshExprMVar (mkForall `z .default nat nat)
      let innerPending ← mkFreshExprMVar nat
      assignDelayedMVar inner.mvarId! #[y] innerPending.mvarId!
      innerPending.mvarId!.assign (mkApp f x)
      let outer ← mkFreshExprMVar (mkForall `w .default nat nat)
      let outerPending ← mkFreshExprMVar nat
      assignDelayedMVar outer.mvarId! #[x] outerPending.mvarId!
      outerPending.mvarId!.assign (mkApp inner hole)
      let e := mkApp outer (mkNatLit 7)
      let e1 ← instantiateMVars e
      let e2 ← instantiateMVars e1
      logInfo m!"after1:{e1.hasExprMVar} after2:{e2.hasExprMVar} eq:{e2 == mkApp f (mkNatLit 7)} res:{e2}"

-- 2. An `elab` command whose body produces that nested delayed MVar pattern must succeed
--    just like stock `elabMutualDef`, which runs `instantiateMVars` again after `elabFunValues`.
elab "mk_nested_delayed%" : term => do
  let nat := Lean.mkConst ``Nat
  let f := Lean.mkConst ``Nat.succ
  withLCtx {} {} do
    withLocalDeclD `x nat fun x => do
      withLocalDeclD `y nat fun y => do
        let hole ← mkFreshExprMVar nat
        let inner ← mkFreshExprMVar (mkForall `z .default nat nat)
        let innerPending ← mkFreshExprMVar nat
        assignDelayedMVar inner.mvarId! #[y] innerPending.mvarId!
        innerPending.mvarId!.assign (mkApp f x)
        let outer ← mkFreshExprMVar (mkForall `w .default nat nat)
        let outerPending ← mkFreshExprMVar nat
        assignDelayedMVar outer.mvarId! #[x] outerPending.mvarId!
        outerPending.mvarId!.assign (mkApp inner hole)
        return mkApp outer (mkNatLit 7)

elab "test_nested_delayed_elab" : command =>
  let _ : Nat := mk_nested_delayed%
  pure ()

test_nested_delayed_elab

-- 3. Multi-level dropping chains (2 and 3 dropping levels, requiring 3 and 4 `instantiateMVars`
--    passes respectively) must succeed in both ordinary `def` and `elab` commands, matching stock
--    `elabMutualDef`'s four passes (`elabFunValues`, post-`elabFunValues`, `MutualClosure.main`,
--    and `instantiateMVarsAtPreDecls`).
def mkDroppingChain (levels : Nat) : MetaM Expr := do
  let nat := Lean.mkConst ``Nat
  let f := Lean.mkConst ``Nat.succ
  withLCtx {} {} do
    withLocalDeclD `x nat fun x => do
      let rec build (k : Nat) (acc : Expr) : MetaM Expr := do
        match k with
        | 0 => pure acc
        | k + 1 =>
          withLocalDeclD `y nat fun y => do
            let hole ← mkFreshExprMVar nat
            let inner ← mkFreshExprMVar (mkForall `z .default nat nat)
            let innerPending ← mkFreshExprMVar nat
            assignDelayedMVar inner.mvarId! #[y] innerPending.mvarId!
            innerPending.mvarId!.assign acc
            build k (mkApp inner hole)
      let body ← build levels (mkApp f x)
      let outer ← mkFreshExprMVar (mkForall `w .default nat nat)
      let outerPending ← mkFreshExprMVar nat
      assignDelayedMVar outer.mvarId! #[x] outerPending.mvarId!
      outerPending.mvarId!.assign body
      pure (mkApp outer (mkNatLit 7))

elab "mk_drop2%" : term => mkDroppingChain 2
elab "mk_drop3%" : term => mkDroppingChain 3
elab "mk_drop4%" : term => mkDroppingChain 4
elab "mk_drop12%" : term => mkDroppingChain 12

def testDrop2Def : Nat := mk_drop2%
def testDrop3Def : Nat := mk_drop3%
def testDrop4Def : Nat := mk_drop4%

def testDrop3LetRec : Nat :=
  let rec go : Nat := 0
  mk_drop3%

def testDrop4LetRec : Nat :=
  let rec go : Nat := 0
  mk_drop4%

elab "test_drop2_elab" : command =>
  let _ : Nat := mk_drop2%
  pure ()

elab "test_drop3_elab" : command =>
  let _ : Nat := mk_drop3%
  pure ()

elab "test_drop4_elab" : command =>
  let _ : Nat := mk_drop4%
  pure ()

elab "test_drop3_letrec_elab" : command =>
  let _ : Nat :=
    let rec go : Nat := 0
    mk_drop3%
  pure ()

elab "test_drop4_letrec_elab" : command =>
  let _ : Nat :=
    let rec go : Nat := 0
    mk_drop4%
  pure ()

test_drop2_elab
test_drop3_elab
test_drop4_elab
test_drop3_letrec_elab
test_drop4_letrec_elab

-- Upper bound: beyond stock's `instantiateMVars` passes, the delayed metavariable reaches the kernel.
/-- error: (kernel) declaration has metavariables 'testDrop12Def' -/
#guard_msgs in
def testDrop12Def : Nat := mk_drop12%
