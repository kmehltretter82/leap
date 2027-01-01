import Lean.Elab.BuiltinCommand
import Lean.Elab.Declaration
import Lean.Elab.ElabRules

open Lean Elab Command

private partial def collectInfo (tree : InfoTree) : Array Info :=
  match tree with
  | .context _ t => collectInfo t
  | .node i children => #[i] ++ children.toArray.flatMap collectInfo
  | .hole _ => #[]

-- Inspect the partial trees directly, before any asynchronous proof is joined.
elab "guard_locals " "[" ids:ident,* "]" cmd:command : command => do
  elabCommand cmd
  let infos := (← getInfoState).trees.toArray.flatMap collectInfo
  let binders := infos.filterMap fun i => do
    let .ofTermInfo i := i | none
    guard i.isBinder
    return i
  let locals := binders.filter fun i => i.stx.isOfKind ``Parser.Command.declId && i.expr.isFVar
  let cmds := if cmd.raw.isOfKind ``Parser.Command.mutual then cmd.raw[1].getArgs else #[cmd.raw]
  let deferred := cmds.size == 1 && cmds[0]![1].isOfKind ``Parser.Command.theorem && Elab.async.get (← getOptions)
  let expected := if deferred then #[] else ids.getElems.map fun id => some id.getId
  unless locals.map (fun i => (i.lctx.find? i.expr.fvarId!).map (·.userName)) == expected do
    throwError "unexpected declaration locals"
  -- A declaration without a name of its own: its constant is at the keyword, its local at an identifier made there.
  for c in cmds, l in locals do
    let decl := c[1]
    let keyword? := if decl.isOfKind ``Parser.Command.example then some decl[0]
      else if decl.isOfKind ``Parser.Command.instance && decl[3].isNone then some decl[1] else none
    let some keyword := keyword? | continue
    unless binders.any fun i => i.expr.isConst && i.stx.isAtom && i.stx.getHeadInfo matches .original .. &&
        i.stx.getRange? == keyword.getRange? do
      throwError "expected the constant's binder at the keyword"
    unless l.stx[0].getHeadInfo matches .synthetic (canonical := true) .. && l.stx.getPos? == keyword.getPos? do
      throwError "expected a local's binder made at the keyword"

set_option Elab.async true
guard_locals [proofTarget] theorem proofTarget (h : True) : True := by exact h
guard_locals [_example] example : True := trivial
guard_locals [_example] example : Nat := 5
guard_locals [testOpaque] unsafe opaque testOpaque : Nat
guard_locals [testInstance] instance testInstance : Inhabited Nat where default := 1
inductive ValueSample where | sample
guard_locals [instInhabitedValueSample] instance : Inhabited ValueSample := ⟨.sample⟩
guard_locals [implicitType, explicitValue] mutual
  def implicitType := 3
  def explicitValue : Nat := implicitType
end
guard_locals [_example] mutual
  example : Nat := 1
end

set_option Elab.async false
guard_locals [proofNow] theorem proofNow (h : True) : True := h
guard_locals [firstProof, nextProof] mutual
  theorem firstProof : True := trivial
  theorem nextProof : True := firstProof
end

section
variable (P : _)
guard_locals [_example] example (h : True ∧ P) : P := h.2
end

-- Force the body's info tree too. Its binder may see section variables that
-- were unavailable in the proof itself.
elab "guard_scope " sectionVar:ident cmd:command : command => do
  elabCommand cmd
  let infos := (← getInfoState).substituteLazy.get.trees.toArray.flatMap collectInfo
  let some (.ofTermInfo i) := infos.find? fun i =>
    if let .ofTermInfo t := i then t.isBinder && t.stx.isOfKind ``Parser.Command.declId else false
    | throwError "expected an auxiliary local"
  unless (i.lctx.findFromUserName? sectionVar.getId).isSome do
    throwError "missing section variable {sectionVar}"

section
variable (unused : Nat)
guard_scope unused theorem proofScope : True := trivial
set_option Elab.async true
guard_scope unused theorem asyncProofScope : True := trivial
end
