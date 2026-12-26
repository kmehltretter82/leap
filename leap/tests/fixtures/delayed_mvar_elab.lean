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
