import Lean
import Aeneas

open AliasedFVarTest

section SetCases

variable {A S} [MySet S A]

-- 1. First Lean frame in proof is `run_term` returning an aliased local (`s₁`) as `induction` target;
--    `Hdisj` must be generalized over `s₁` as in stock Lean.
theorem ind_on_aliased_set {s₁ s₂ : S} (Hdisj : MySet.disj s₁ s₂) : s₁ = s₁ := by
  induction use_local% s₁ using MySet.ind with
  | empty =>
    have _ : MySet.disj MySet.empty s₂ := Hdisj
    rfl
  | insert a s _ =>
    have _ : MySet.disj (MySet.insert a s) s₂ := Hdisj
    rfl

-- 2. `match` on aliased locals from `run_term` must generalize hypotheses mentioning them.
theorem match_on_aliased_opt {x y : Option S} (h : (match x, y with | some _, some _ => True | _, _ => False)) :
    True := by
  match use_local% x, use_local% y with
  | some _, some _ => exact h
  | none, _ => exact h.elim
  | some _, none => exact h.elim

end SetCases

-- 3. `induction ... generalizing` on an aliased hypothesis (`hp`) must find `hp` in the goal context.
section PermCase

variable {α : Type _}

theorem ind_generalizing_aliased {l1 l2 l3 : List α} (hd : l1 = l2) (hp : PairPerm l2 l3) :
    PairPerm l1 l3 := by
  induction use_local% hp generalizing l1 with
  | refl _ => exact hd ▸ .refl _
  | cons x _ ih =>
    subst hd
    exact .cons x (ih rfl)

end PermCase

-- 4. Dependent induction target (`TT`) whose alias appears in `Ψ : TT.Arg → Prop`.
section TeleCase

variable {TT : Tele}

theorem ind_dependent_aliased (Ψ : TT.Arg → Prop) : tforall Ψ → ∀ x, Ψ x := by
  induction use_local% TT with
  | nil =>
    intro h x
    cases x
    exact h
  | cons b ih =>
    intro h x
    exact ih x.1 (fun xs => Ψ ⟨x.1, xs⟩) (h x.1) x.2

end TeleCase

-- 5. Simproc returning an aliased local inside `simp` as the first Lean frame of a proof.
section SimprocCase

variable {α : Type _}

theorem simproc_on_aliased_local (f : α → Nat) (a : α) : mark (f a) = f a := by
  simp [reduceMark]

end SimprocCase
