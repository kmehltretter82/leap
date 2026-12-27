import Lean

open Lean Elab Term Meta

namespace LeafSyntaxKind

class Tag (α : Type) where
  val : α

instance : Tag Nat := ⟨7⟩

def taggedVal {α : Type} [Tag α] : α := Tag.val

namespace ScopedTermElab

@[scoped term_elab ident]
def elabTaggedIdent : TermElab := fun stx expectedType? => do
  let e ← elabIdent stx expectedType?
  if e.isAppOf ``taggedVal && e.getAppNumArgs >= 1 then
    let α := e.getArg! 0
    if (← instantiateMVars α).isMVar then
      discard <| isDefEq α (mkConst ``Nat)
  return e

end ScopedTermElab

namespace ScopedIdentMacro

@[scoped macro ident]
def macroMagicIdent : Macro := fun stx => do
  if stx.getId == `magicIdent then
    `((42 : Nat))
  else
    Macro.throwUnsupported

end ScopedIdentMacro

end LeafSyntaxKind
