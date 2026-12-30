import Lean
open Lean Meta

theorem use (_p q : Prop) (h : q) : q := h

/-- `depth` nested goals, each after an `intro`. Each proof mentions a metavariable that is assigned later. -/
partial def nest (g : MVarId) (depth : Nat) : MetaM Unit := do
  if depth == 0 then g.assign (mkConst ``trivial); return
  let (x, g) ← g.intro1
  g.withContext do
    let t ← g.getType
    let p ← mkFreshExprMVar (mkSort .zero)
    let n ← mkFreshExprSyntheticOpaqueMVar t
    g.assign (mkApp3 (mkConst ``use) p t n)
    p.mvarId!.assign (mkFVar x)
    nest n.mvarId! (depth - 1)

def cost (depth : Nat) : MetaM Nat := do
  let mut ty := mkConst ``True
  for _ in [0:depth] do ty := mkForall `x .default (mkSort .zero) ty
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  nest g.mvarId! depth
  -- Uses the proof, and makes leap shorten the assignments in it.
  discard <| isDefEq g (← mkFreshExprMVar ty)
  let h ← IO.getNumHeartbeats
  discard <| instantiateMVars g
  return (← IO.getNumHeartbeats) - h

set_option maxRecDepth 100000
run_meta do
  let (short, long) := (← cost 40, ← cost 160)
  unless long ≤ 6 * short do
    throwError "four times the nested goals take {long} heartbeats, not about four times {short}"
