import Lean
open Lean Elab Command Term

/-- `text` without the numbers of metavariables, which depend on how many an implementation makes. -/
def withoutNumbers (text : String) : String := Id.run do
  let mut out := ""
  let mut digits := false
  for c in text.toList do
    if digits && c.isDigit then continue
    out := out.push c
    digits := ["?m.", "?u.", "_uniq.", "_hyg."].any (out.endsWith ·)
  return out

/-- A command's info trees as `#info_trees` prints them. -/
elab "#trees_in " c:command : command => do
  elabCommand c
  for tree in ← getInfoTrees do
    logInfo (withoutNumbers (← tree.format).pretty)

structure Bar where
  a : Nat
  b : Option Nat := none
structure Foo where
  a : Nat
def bar : Bar := { a := 1 }

#trees_in example (y : Foo) (h : y.a = bar.a) : Nat := match y, h with | ⟨.(bar.1)⟩, rfl => 0
#trees_in example (xs : List Nat) : Nat := match xs with | t@(b :: _) => t.length + b | [] => 0
#trees_in example (p : Nat × Nat) : Nat := match p with | (a, b) => a.succ.add b
#trees_in example (x : Option Nat) : Option Nat := match x with | some (a + 1) | .some a => pure a | none => none
#trees_in example : Bar := ⟨(⟨1, none⟩ : Bar).a, bar.b⟩
#trees_in example (n : Nat) : Nat := (match n with | 0 => fun x => x | n + 1 => fun x => x + n) 3
#trees_in example (s : Bar) : Nat := match s with | { a, b := some c } => a + c | { a := n, .. } => n
#trees_in example (s : Bar) : Nat := match s with | .mk (b := none) (a := x) => x | Bar.mk a (some _) => a
#trees_in example (x : Nat × Nat) : Nat := match h : x.1, x.2 with | 0, _ | _, 0 => 1 | a + 1, b + 1 => a + b
#trees_in example (x : Option Nat) : Nat := match x with | @some _ a => a | @none .(_) => 0
#trees_in example (x : Nat) (h : x + 1 = 0) : Nat := nomatch h, (x + 1)
#trees_in example : (Nat → Nat) × Nat := ((· + 1), (2))
#trees_in example := (· + 1 : Nat → Nat)

-- Elaborators that a file declares come before Lean's own, each with its node; the last one that is tried elaborates the term.
namespace Succeeds
@[scoped term_elab Lean.Parser.Term.«match»] def forMatch : TermElab := fun _ _ => pure (mkNatLit 42)
#trees_in example (n : Nat) : Nat := match n with | 0 => 1 | _ => 2
end Succeeds
namespace Declines
@[scoped term_elab Lean.Parser.Term.«match»] def forMatch : TermElab := fun stx _ => do
  addTermInfo' stx (mkNatLit 17) (elaborator := `Declines.beforeDecline)
  throwUnsupportedSyntax
@[scoped term_elab Lean.Parser.Term.typeAscription] def forAscription : TermElab := fun _ _ => throwUnsupportedSyntax
@[scoped term_elab Lean.Parser.Term.nomatch] def forNomatch : TermElab := fun _ _ => throwUnsupportedSyntax
#trees_in example (n : Nat) : Nat := match n with | 0 => 1 | _ => 2
#trees_in example (n : Nat) : Nat := (n : Nat)
#trees_in example := (· + 1 : Nat → Nat)
#trees_in example (n : Nat) (h : n + 1 = 0) : Nat := nomatch h, (n + 1)
end Declines
namespace Macros
-- Lean expands parentheses and an ascription that is a `·` function before it tries an elaborator.
@[scoped term_elab Lean.Parser.Term.paren] def forParen : TermElab := fun _ _ => pure (mkNatLit 42)
@[scoped term_elab Lean.Parser.Term.typeAscription] def forAscription : TermElab := fun _ _ => pure (mkNatLit 42)
#trees_in example (n : Nat) : Nat := (n)
#trees_in example := (· + 1 : Nat → Nat)
#trees_in example (n : Nat) : Nat := (n : Nat)
end Macros

-- The type of each term of a declaration, as a linter sees it once the declaration is over.
run_cmd addLinter { name := `types, run := fun stx => do
  unless stx.isOfKind ``Parser.Command.declaration do return
  for tree in ← getInfoTrees do
    let rows ← tree.foldInfoM (init := #[]) fun ctx info rows => do
      let .ofTermInfo i := info | return rows
      return rows.push <| ← ctx.runMetaM i.lctx do
        try return s!"{i.elaborator} : {← Meta.ppExpr (← Meta.inferType i.expr)}; {← Meta.ppExpr (← Meta.whnf i.expr)}"
        catch ex => return s!"{i.elaborator} : {← ex.toMessageData.toString}"
    logInfo (withoutNumbers ("\n".intercalate rows.toList)) }

example (xs : List Nat) : Nat := match xs with | t@(b :: _) => t.length + b | [] => 0
example (n : Nat) : Nat := (match n with | 0 => fun x => x | n + 1 => fun x => x + n) 3
def f (x : Option Nat) : Option Nat := match x with | some (a + 1) | .some a => pure a | none => none
