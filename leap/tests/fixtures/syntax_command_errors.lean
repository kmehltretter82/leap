import Lean
open Lean Elab Command Term

/-! Errors in the bodies of commands that extend the syntax. -/

elab "#a" : command => do
  let mark := ""
  if ["?m."].any mark.endsWith then logInfo "x"
elab "#b" : command => do
  logInfo (1 + "x")
elab "c%" : term => do
  let x ← foo
  return x
elab "d%" x:term : term => do
  elabTerm x (some 3)
macro "e%" x:term : term => do
  let y := x.foo
  `($y)
macro_rules
  | `(d% $x) => return (3 : Nat)
elab_rules : term
  | `(d% $x) => do logInfo (1 + "x"); throwUnsupportedSyntax
elab "f%" : term => do
  let rec g (n : Nat) : Nat := n + "a"
  return mkNatLit (g 1)
elab "g%" : term => do
  let x := none
  return mkNatLit 1
elab "h%" x:term : term <= t => do
  exact elabTerm x t
macro "i%" : term => `(1) + 1
elab "j%" x:term : term => (fun y => y) x
elab "k%" : tactic => do
  let y : Nat := ← Tactic.getMainGoal
elab "l%" : term => do
  throwError "at {(← read).nothing}"
elab "m%" : command => fun x => x
elab "n%" : term => return _
elab "o%" : term => sorry
macro "p%" x:ident : command => `(def $x := $y)

-- The commands themselves, whose elaborators failed.
#a
example := c%
example := d% 2
example : Nat := h% 3
example := f%

-- A `let` without a type in an ordinary definition.
def g : TermElabM Expr := do
  let x := none
  return mkNatLit 1

-- Bodies with a metavariable that no error names.
elab "freshHole%" : term <= expected => Meta.mkFreshExprMVar expected
elab "badBody%" : term => freshHole%
#check Nat
example := badBody%
elab "badCommand" : command => freshHole%
badCommand
macro "badMacro%" : term => freshHole%
example := badMacro%
elab "badRec%" : term => do
  let rec f (n : Nat) : Nat := freshHole%
  return mkNatLit (f 1)
example := badRec%
def ordinary : TermElab := fun _ _ => freshHole%
#print axioms ordinary
elab "good%" : term => pure (mkNatLit 1)
#eval good%

-- Bodies and other definitions with a local variable that isn't theirs.
elab "freshApp%" : term <= expected => Meta.withLocalDeclD `tmp expected fun x =>
  return mkApp2 (mkConst ``id [.one]) expected x
elab "badApp%" : term => freshApp%
#check String
example := badApp%
def recursive (n : Nat) : Nat := match n with
  | 0 => 0
  | n + 1 => recursive n + freshHole%
#print axioms recursive
macro "badMacroApp%" : term => freshApp%
example := badMacroApp%
elab "badCommandApp" : command => freshApp%
badCommandApp
elab "badRecApp%" : term => do
  let rec f (n : Nat) : Nat := freshApp%
  return mkNatLit (f 1)
example := badRecApp%
def ordinaryApp : TermElab := fun _ _ => freshApp%
#print axioms ordinaryApp
def withRec (n : Nat) : Nat := f n
where f (n : Nat) : Nat := freshApp%
#print axioms withRec
theorem proof : 1 = 1 := freshApp%
#print axioms proof

-- One command that makes a definition for each kind of syntax: each has its own errors.
syntax "firstElab%" : term
syntax "secondElab%" : term
elab_rules : term
  | `(firstElab%) => return _
  | `(secondElab%) => return _
macro_rules
  | `(firstElab%) => return _
  | `(secondElab%) => return _
