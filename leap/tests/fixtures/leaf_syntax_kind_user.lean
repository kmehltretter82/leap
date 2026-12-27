import Lean
import Aeneas

open Lean Elab Term Meta LeafSyntaxKind

-- 1. Without opening `ScopedTermElab`, `taggedVal` leaves `α` unsolved.
/--
error: typeclass instance problem is stuck
  Tag ?m.4

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Tag` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in
def failsWithoutScope := taggedVal

-- 2. Opening `ScopedTermElab` activates `@[scoped term_elab ident]` on bare identifiers.
section WithTermElab
open scoped ScopedTermElab

def usesScopedTermElab := taggedVal

example : usesScopedTermElab = 7 := rfl

theorem usesScopedTermElabInTactic : usesScopedTermElab = 7 := by
  let v := taggedVal
  have hv : v = 7 := rfl
  exact hv

end WithTermElab

-- 3. Opening `ScopedIdentMacro` activates `@[scoped macro ident]` in term position and `expandMacro?`.
section WithIdentMacro
open scoped ScopedIdentMacro

def usesScopedMacro : Nat := magicIdent

example : usesScopedMacro = 42 := rfl

elab "check_expand_ident" : command => do
  let stx := mkIdent `magicIdent
  let expanded? ← liftMacroM <| expandMacro? stx
  logInfo m!"expand_ident={expanded?.isSome}"

/-- info: expand_ident=true -/
#guard_msgs in
check_expand_ident

end WithIdentMacro

-- 4. Same-module `macro_rules (kind := ident)` expands bare identifiers.
section LocalIdentMacro
local macro_rules (kind := ident)
  | stx =>
    if stx.getId == `localMagic then
      `((99 : Nat))
    else
      Macro.throwUnsupported

def usesLocalMacro : Nat := localMagic

example : usesLocalMacro = 99 := rfl

end LocalIdentMacro
