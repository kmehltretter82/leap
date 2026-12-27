import Lean
/-! Info trees that elaborators make by hand, for Lean's default linters. -/
open Lean Elab Term Meta

/-- A constant at the syntax of a variable, but for a tail that no user wrote. -/
elab "bindVar " v:ident : term => do
  withLocalDeclD v.getId (mkConst ``Nat) fun e => do
    addTermInfo' v e (isBinder := true)
    let .original lead pos trail stop := v.raw.getHeadInfo | throwError "expected original"
    let hd := Syntax.atom (.original lead pos trail pos) ""
    let tail := Syntax.atom (.synthetic pos stop false) "extra"
    addTermInfo' (.node .none `someKind #[hd, tail]) (mkConst ``Nat) (isBinder := true)
    return mkNatLit 0
def a1 := bindVar xyz

/-- A variable that stands for itself. -/
elab "selfAlias" : term => do
  let some x := (← getLCtx).findFromUserName? `x | throwError "expected x"
  pushInfoLeaf (.ofFVarAliasInfo ⟨`x, x.fvarId, x.fvarId⟩)
  return mkNatLit 0
set_option linter.unusedVariables false
def b1 (x : Nat) : Nat := selfAlias
