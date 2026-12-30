/-! The sort in a type mismatch is that of the type as the elaborator has it. For an instance's output that is the sort the instance's class
gives it, with other universe levels than the sort of the output's value. -/
universe uA uB uA₁ uA₂

structure PF where
  A : Type uA
  B : A → Type uB

def PF.sum (P : PF.{uA₁, uB}) (Q : PF.{uA₂, uB}) : PF.{max uA₁ uA₂, uB} := ⟨P.A ⊕ Q.A, Sum.elim P.B Q.B⟩

instance : HAdd PF.{uA₁, uB} PF.{uA₂, uB} PF.{max uA₁ uA₂, uB} := ⟨PF.sum⟩

/--
error: Type mismatch
  P + Q
has type
  PF.{max uA₁ uA₂, uB}
of sort
  Type (max (max (uA₁ + 1) (uA₂ + 1)) (uB + 1))
but is expected to have type
  PF.{uA₁, uB}
of sort `Type (max (uA₁ + 1) (uB + 1))`
-/
#guard_msgs in
example (P : PF.{uA₁, uB}) (Q : PF.{uA₂, uB}) : PF.{uA₁, uB} := P + Q

/--
error: Type mismatch
  P.sum Q
has type
  PF
of sort
  Type (max ((max uA₁ uA₂) + 1) (uB + 1))
but is expected to have type
  Nat
of sort `Type`
-/
#guard_msgs in
example (P : PF.{uA₁, uB}) (Q : PF.{uA₂, uB}) : Nat := P.sum Q

#check fun (P : PF.{uA₁, uB}) (Q : PF.{uA₂, uB}) => P + Q
