import Lean

open Lean Elab Term Meta

namespace AliasedFVarTest

syntax (name := useLocalTerm) "use_local% " ident : term

@[term_elab useLocalTerm]
def elabUseLocal : TermElab := fun stx expectedType? => do
  elabIdent stx[1] expectedType?

class MySet (S : Type _) (A : outParam (Type _)) where
  empty : S
  insert : A → S → S
  disj : S → S → Prop
  ind : {P : S → Prop} → (empty : P empty) → (insert : ∀ a s, P s → P (insert a s)) → ∀ s, P s

inductive Tele : Type 1
  | nil : Tele
  | cons {X : Type} (b : X → Tele) : Tele

def Tele.Arg : Tele → Type
  | .nil => PUnit
  | .cons (X := X) b => (x : X) × (b x).Arg

def tforall : {TT : Tele} → (TT.Arg → Prop) → Prop
  | .nil, Ψ => Ψ PUnit.unit
  | .cons _, Ψ => ∀ x, tforall fun xs => Ψ ⟨x, xs⟩

inductive PairPerm {α : Type _} : List α → List α → Prop
  | refl (l : List α) : PairPerm l l
  | cons (x : α) {l₁ l₂ : List α} : PairPerm l₁ l₂ → PairPerm (x :: l₁) (x :: l₂)

def mark (x : Nat) : Nat := x

simproc_decl reduceMark (mark _) := fun e => do
  let some arg := e.app1? ``mark | return .continue
  return .done { expr := arg }

end AliasedFVarTest
