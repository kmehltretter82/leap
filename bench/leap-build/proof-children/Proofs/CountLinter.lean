import Lean
open Lean Elab Command

/-- Counts theorems, and tells each its number. -/
initialize _theorems : StatefulLinter Nat Unit ← registerStatefulLinter (init := 0) (post := fun stx n _ _ _ => do
  unless (stx.find? (·.isOfKind ``Lean.Parser.Command.theorem)).isSome do return n
  logInfoAt stx m!"theorem {n + 1}"
  return n + 1)
