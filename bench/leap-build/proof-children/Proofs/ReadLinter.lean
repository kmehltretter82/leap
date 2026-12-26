import Lean
open Lean Elab Command

/-- Counts definitions, and tells every theorem how many came before it. -/
initialize _defs : StatefulLinter Nat Unit ← registerStatefulLinter (init := 0) (post := fun stx n _ _ _ => do
  if (stx.find? (·.isOfKind ``Lean.Parser.Command.definition)).isSome then return n + 1
  if (stx.find? (·.isOfKind ``Lean.Parser.Command.theorem)).isSome then logInfoAt stx m!"definitions so far: {n}"
  return n)
