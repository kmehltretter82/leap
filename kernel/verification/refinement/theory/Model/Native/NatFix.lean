module

public import Model.Native.FuelRec

/-!
# Well-founded recursion (`WellFounded.Nat.fix`)

`FixHeads`, `FixSch`/`FixSchC`, `UnfoldSch`/`UnfoldSchC`, `BodyEval`,
`fix_cdite_reduce`, `fix_ifTrue_eval`, `fix_go_succ`, `fix_go_eval`, `fix_loop_eval`, `fix_eager_lit`, `fix_eval`.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-- Closed heads for `WellFounded.Nat.fix` on pairs of naturals. -/
structure FixHeads {ζ : Sigs} (E : Env ζ) where
  build ::
  sigma : Expr ζ 0 0
  mk : Expr ζ 0 0
  cases : Expr ζ 0 0
  go : Expr ζ 0 0
  eager : Expr ζ 0 0
  natRec : Expr ζ 0 0
  initial : Expr ζ 0 0
  descent : Expr ζ 0 0
  eq : Expr ζ 0 0
  decEqNat : Expr ζ 0 0
  decEqBool : Expr ζ 0 0
  beq : Expr ζ 0 0

namespace FixHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
  (F : FuelHeads E) (X : FixHeads E)

def family {n : Nat} : Expr ζ 0 n := konst P.N P.N
def sig {n : Nat} : Expr ζ 0 n := ap (w X.sigma) ([P.N, FixHeads.family P])
def pair {n : Nat} (m k : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.mk) ([P.N, FixHeads.family P, m, k])
/-- `fun s => PSigma.casesOn s fun m _ => m` (`:1303-1315`). -/
def measure {n : Nat} : Expr ζ 0 n :=
  .lam (X.sig P) (ap (w X.cases) ([P.N, FixHeads.family P, konst (X.sig P) P.N, .var (Fin.last n),
    .lam P.N (konst P.N (.var (Fin.last (n + 1))))]))
def mu {n : Nat} (s : Expr ζ 0 n) : Expr ζ 0 n := .app (X.measure P) s
/-- `(y : sig) → μ y < μ s → Nat` (`:1321-1330`). -/
def recTy {n : Nat} (s : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk)) P.N)
/-- `(s : sig) → recTy s → Nat` (`:1332-1339`). -/
def funTy {n : Nat} : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (X.recTy P F (.var (Fin.last n))) P.N)
def fixGo {n : Nat} (g fuel s h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.go) ([X.sig P, konst (X.sig P) P.N, X.measure P, g, fuel, s, h])
def descentApp {n : Nat} (k s hs y hy : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.descent) ([X.sig P, X.measure P, k, s, hs, y, hy])
/-- `fun (y : sig) (hy : μ y < μ s) => go g k y (descent k s hs y hy)` (`:1357-1368`). -/
def recursion {n : Nat} (g k s hs : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (X.sig P) (.lam (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk))
    (X.fixGo P g.wk.wk k.wk.wk (.var (Fin.last n).castSucc)
      (X.descentApp P k.wk.wk s.wk.wk hs.wk.wk (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))))
def eagerApp {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n := .app (w X.eager) e
def eqApp {n : Nat} (α a b : Expr ζ 0 n) : Expr ζ 0 n := ap (w X.eq) ([α, a, b])
def eqNat {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := X.eqApp P.N a b
def ifTrue {n : Nat} (t a b : Expr ζ 0 n) : Expr ζ 0 n :=
  L.cditeNat P (X.eqApp Bl.B t (Bl.BL true)) (ap₂ (w X.decEqBool) t (Bl.BL true)) a b
/-- `fun m n (R : recTy ⟨m, n⟩) => g ⟨m, n⟩ R` (`:1394-1405`). -/
def stepLam {n : Nat} (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam P.N (.lam P.N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (ap g.wk.wk.wk ([X.pair P (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc),
      .var (Fin.last (n + 2))]))))
/-- `(m n : Nat) → recTy ⟨m, n⟩ → Nat` (`:1407-1416`). -/
def stepTy {n : Nat} : Expr ζ 0 n :=
  .forallE P.N (.forallE P.N
    (arrow (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))) P.N))
/-- The fallback uses the initial bound for the input to the zero branch. -/
def fixBase {n : Nat} (g s : Expr ζ 0 n) : Expr ζ 0 n :=
  X.fixGo P g (P.S (X.mu P s)) s (ap (w X.initial) ([X.sig P, X.measure P, s]))

/-- The outer call accepts a decrease proof but recurses on fuel alone. -/
def fixCall {n : Nat} (ih s : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (X.sig P) (konst (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk))
    (.app ih.wk (.var (Fin.last n))))

def fixLoop {n : Nat} (g fuel : Expr ζ 0 n) : Expr ζ 0 n :=
  let ty := arrow (X.sig P) P.N
  let base := Expr.lam (X.sig P) (X.fixBase P g.wk (.var (Fin.last n)))
  let step := konst P.N (.lam ty (.lam (X.sig P)
    (ap g.wk.wk ([.var (Fin.last (n + 1)),
      X.fixCall P F (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))]))))
  ap (w X.natRec) ([konst P.N ty, base, step, fuel])

/-- Step telescope `(G : funTy) (k : Nat) (s : sig) (hs : μ s < succ k)` (`:1455-1467`). -/
abbrev fixTele : Ctx ζ 0 0 4 :=
  tele4 (X.funTy P F) P.N (X.sig P) (F.ltApp P (X.mu P (v 2)) (P.S (v 1)))
/-- Step-body telescope `(m n : Nat) (R : recTy ⟨m, n⟩)` (`:1708-1716`). -/
abbrev stepCtx : Ctx ζ 0 0 3 :=
  tele3 P.N P.N (X.recTy P F (X.pair P (v 0) (v 1)))

@[simp] theorem family_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (FixHeads.family P).subst σ = FixHeads.family P := by
  simp [family]

@[simp] theorem sig_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.sig P).subst σ = X.sig P := by
  simp [sig]

@[simp] theorem pair_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.pair P a b).subst σ = X.pair P (a.subst σ) (b.subst σ) := by
  simp [pair]

@[simp] theorem measure_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.measure P).subst σ = X.measure P := by
  simp [measure, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

@[simp] theorem mu_subst {k m : Nat} (s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.mu P s).subst σ = X.mu P (s.subst σ) := by
  simp [mu, Expr.subst_app]

@[simp] theorem recTy_subst {k m : Nat} (s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.recTy P F s).subst σ = X.recTy P F (s.subst σ) := by
  simp [recTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem funTy_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.funTy P F).subst σ = X.funTy P F := by
  simp [funTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem fixGo_subst {k m : Nat} (g fuel s h : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.fixGo P g fuel s h).subst σ =
      X.fixGo P (g.subst σ) (fuel.subst σ) (s.subst σ) (h.subst σ) := by
  simp [fixGo]

@[simp] theorem descentApp_subst {k m : Nat} (kv s hs y hy : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.descentApp P kv s hs y hy).subst σ =
      X.descentApp P (kv.subst σ) (s.subst σ) (hs.subst σ) (y.subst σ) (hy.subst σ) := by
  simp [descentApp]

@[simp] theorem recursion_subst {k m : Nat} (g kv s hs : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.recursion P F g kv s hs).subst σ =
      X.recursion P F (g.subst σ) (kv.subst σ) (s.subst σ) (hs.subst σ) := by
  simp [recursion, Expr.subst_lam, Expr.subst_var]

@[simp] theorem eagerApp_subst {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eagerApp e).subst σ = X.eagerApp (e.subst σ) := by
  simp [eagerApp, Expr.subst_app]

@[simp] theorem eqApp_subst {k m : Nat} (α a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eqApp α a b).subst σ = X.eqApp (α.subst σ) (a.subst σ) (b.subst σ) := by
  simp [eqApp]

@[simp] theorem eqNat_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.eqNat P a b).subst σ = X.eqNat P (a.subst σ) (b.subst σ) := by
  simp [eqNat]

@[simp] theorem ifTrue_subst {k m : Nat} (t a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.ifTrue P Bl L t a b).subst σ =
      X.ifTrue P Bl L (t.subst σ) (a.subst σ) (b.subst σ) := by
  simp [ifTrue]

@[simp] theorem stepLam_subst {k m : Nat} (g : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.stepLam P F g).subst σ = X.stepLam P F (g.subst σ) := by
  simp [stepLam, Expr.subst_app, Expr.subst_lam, Expr.subst_var]

@[simp] theorem stepTy_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (X.stepTy P F).subst σ = X.stepTy P F := by
  simp [stepTy, Expr.subst_forallE, Expr.subst_var]

@[simp] theorem fixBase_subst {k m : Nat} (g s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.fixBase P g s).subst σ = X.fixBase P (g.subst σ) (s.subst σ) := by
  simp [fixBase, Expr.subst_app]

@[simp] theorem fixCall_subst {k m : Nat} (ih s : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.fixCall P F ih s).subst σ = X.fixCall P F (ih.subst σ) (s.subst σ) := by
  simp [fixCall, Expr.subst_lam, Expr.subst_var, Expr.subst_app]

@[simp] theorem fixLoop_subst {k m : Nat} (g fuel : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (X.fixLoop P F g fuel).subst σ = X.fixLoop P F (g.subst σ) (fuel.subst σ) := by
  simp [fixLoop, Expr.subst_lam, Expr.subst_var]

end FixHeads

/-- `fix_schemas` (the fallback, outer loop, measure, logic and step equations), parameterized by `S`. -/
structure FixSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (Bl : Bools E)
    (L : LogicHeads E) (F : FuelHeads E) (X : FixHeads E) : Prop where
  -- `fix_recursion_schemas` (`:1470-1519`, 5 schemas)
  goStep        : S (X.fixTele P F) P.N
                    (X.fixGo P (v 0) (P.S (v 1)) (v 2) (v 3))
                    (ap (v 0) ([v 2, X.recursion P F (v 0) (v 1) (v 2) (v 3)]))
  recursionType : S (X.fixTele P F) (X.recTy P F (v 2))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))
  recursionBeta : S (((X.fixTele P F).snoc (X.sig P)).snoc
                    (F.ltApp P (X.mu P (v 4)) (X.mu P (v 2)))) P.N
                    (ap (X.recursion P F (v 0) (v 1) (v 2) (v 3)) ([v 4, v 5]))
                    (X.fixGo P (v 0) (v 1) (v 4) (X.descentApp P (v 1) (v 2) (v 3) (v 4) (v 5)))
  recProofType  : S (tele5 P.N (X.sig P) (F.ltApp P (X.mu P (v 1)) (P.S (v 0)))
                    (X.sig P) (F.ltApp P (X.mu P (v 3)) (X.mu P (v 1))))
                    (F.ltApp P (X.mu P (v 3)) (v 0))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))
  goCongr       : S (tele4 (X.funTy P F) P.N (X.sig P) (F.ltApp P (X.mu P (v 2)) (v 1))) P.N
                    (X.fixGo P (v 0) (v 1) (v 2) (v 3)) (X.fixGo P (v 0) (v 1) (v 2) (v 3))
  -- `fix_measure_schemas` (`:1522-1557`, 5 schemas)
  pairCongr     : S (tele2 P.N P.N) (X.sig P) (X.pair P (v 0) (v 1)) (X.pair P (v 0) (v 1))
  ltCongr       : S (tele2 (X.sig P) P.N) prop
                    (F.ltApp P (X.mu P (v 0)) (v 1)) (F.ltApp P (X.mu P (v 0)) (v 1))
  ltMeasure     : S (tele3 P.N P.N P.N) prop
                    (F.ltApp P (X.mu P (X.pair P (v 0) (v 1))) (v 2)) (F.ltApp P (v 0) (v 2))
  eagerUnfold   : S (tele1 P.N) P.N
                    (X.eagerApp (v 0)) (X.ifTrue P Bl L (ap₂ (w X.beq) (v 0) (v 0)) (v 0) (v 0))
  eagerCongr    : S (tele1 P.N) P.N (X.eagerApp (v 0)) (X.eagerApp (v 0))
  -- `fix_logic_schemas` (`:1560-1610`, 8 schemas)
  cditeCongr    : S (tele4 prop (L.dec (v 0)) P.N P.N) P.N
                    (L.cditeNat P (v 0) (v 1) (v 2) (v 3)) (L.cditeNat P (v 0) (v 1) (v 2) (v 3))
  constLamType  : S (tele2 prop P.N) (arrow (v 0) P.N)
                    (konst (v 0) (v 1)) (konst (v 0) (v 1))
  constBeta     : S (tele3 prop P.N (v 0)) P.N (.app (konst (v 0) (v 1)) (v 2)) (v 1)
  notType       : S (tele1 prop) prop (L.not (v 0)) (L.not (v 0))
  eqNatType     : S (tele2 P.N P.N) prop (X.eqNat P (v 0) (v 1)) (X.eqNat P (v 0) (v 1))
  eqBoolType    : S (tele2 Bl.B Bl.B) prop (X.eqApp Bl.B (v 0) (v 1)) (X.eqApp Bl.B (v 0) (v 1))
  decEqBoolType : S (tele2 Bl.B Bl.B) (L.dec (X.eqApp Bl.B (v 0) (v 1)))
                    (ap₂ (w X.decEqBool) (v 0) (v 1)) (ap₂ (w X.decEqBool) (v 0) (v 1))
  trueType      : S tele0 Bl.bool Bl.tt Bl.tt
  -- `fix_step_schemas` (2 schemas)
  stepBeta      : S (tele4 (X.funTy P F) P.N P.N (X.recTy P F (X.pair P (v 1) (v 2)))) P.N
                    (ap (X.stepLam P F (v 0)) ([v 1, v 2, v 3]))
                    (ap (v 0) ([X.pair P (v 1) (v 2), v 3]))
  stepCongr     : S (tele4 (X.stepTy P F) P.N P.N (X.recTy P F (X.pair P (v 1) (v 2)))) P.N
                    (ap (v 0) ([v 1, v 2, v 3])) (ap (v 0) ([v 1, v 2, v 3]))
  -- `fix_loop_schemas`
  loopZero      : S (tele2 (X.funTy P F) (X.sig P)) P.N
                    (.app (X.fixLoop P F (v 0) P.Z) (v 1)) (X.fixBase P (v 0) (v 1))
  loopStep      : S (tele3 (X.funTy P F) P.N (X.sig P)) P.N
                    (.app (X.fixLoop P F (v 0) (P.S (v 1))) (v 2))
                    (ap (v 0) ([v 2, X.fixCall P F (X.fixLoop P F (v 0) (v 1)) (v 2)]))
  callType      : S (tele3 (X.funTy P F) P.N (X.sig P)) (X.recTy P F (v 2))
                    (X.fixCall P F (X.fixLoop P F (v 0) (v 1)) (v 2))
                    (X.fixCall P F (X.fixLoop P F (v 0) (v 1)) (v 2))
  callBeta      : S (tele5 (X.funTy P F) P.N (X.sig P) (X.sig P)
                    (F.ltApp P (X.mu P (v 3)) (X.mu P (v 2)))) P.N
                    (ap (X.fixCall P F (X.fixLoop P F (v 0) (v 1)) (v 2)) ([v 3, v 4]))
                    (.app (X.fixLoop P F (v 0) (v 1)) (v 3))

abbrev FixSch {ζ : Sigs} {E : Env ζ} := FixSchS (E := E) (Inst E)
abbrev FixSchC {ζ : Sigs} {E : Env ζ} := FixSchS (E := E) (ClosedCheck E)

theorem FixSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {Bl : Bools E} {L : LogicHeads E} {F : FuelHeads E} {X : FixHeads E}
    (h : FixSchS S₁ P Bl L F X) : FixSchS S₂ P Bl L F X where
  goStep := f h.goStep
  recursionType := f h.recursionType
  recursionBeta := f h.recursionBeta
  recProofType := f h.recProofType
  goCongr := f h.goCongr
  pairCongr := f h.pairCongr
  ltCongr := f h.ltCongr
  ltMeasure := f h.ltMeasure
  eagerUnfold := f h.eagerUnfold
  eagerCongr := f h.eagerCongr
  cditeCongr := f h.cditeCongr
  constLamType := f h.constLamType
  constBeta := f h.constBeta
  notType := f h.notType
  eqNatType := f h.eqNatType
  eqBoolType := f h.eqBoolType
  decEqBoolType := f h.decEqBoolType
  trueType := f h.trueType
  stepBeta := f h.stepBeta
  stepCongr := f h.stepCongr
  loopZero := f h.loopZero
  loopStep := f h.loopStep
  callType := f h.callType
  callBeta := f h.callBeta

/-- `unfolds_to_fix` checks the operation on arbitrary arguments and its step functional. -/
structure UnfoldSchS {ζ : Sigs} {E : Env ζ} (S : SchemaPred ζ) (P : Peano E) (F : FuelHeads E)
    (X : FixHeads E) (op g body : Expr ζ 0 0) : Prop where
  funType   : S tele0 (X.funTy P F) g g
  unfold    : S (tele2 P.N P.N) P.N (ap₂ (w op) (v 0) (v 1))
                (.app (X.fixLoop P F (w g) (X.eagerApp (P.S (v 0)))) (X.pair P (v 0) (v 1)))
  step      : S tele0 (X.stepTy P F) (X.stepLam P F g) body

abbrev UnfoldSch {ζ : Sigs} {E : Env ζ} := UnfoldSchS (E := E) (Inst E)
abbrev UnfoldSchC {ζ : Sigs} {E : Env ζ} := UnfoldSchS (E := E) (ClosedCheck E)

theorem UnfoldSchS.map {ζ : Sigs} {E : Env ζ} {S₁ S₂ : SchemaPred ζ}
    (f : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {P : Peano E} {F : FuelHeads E} {X : FixHeads E} {op g body : Expr ζ 0 0}
    (h : UnfoldSchS S₁ P F X op g body) : UnfoldSchS S₂ P F X op g body where
  funType := f h.funType
  unfold := f h.unfold
  step := f h.step

/-- Step-body contract for `WellFounded.Nat.fix` (`FA/NatFix.lean:358-365`). -/
def BodyEval {ζ : Sigs} {E : Env ζ} (P : Peano E) (F : FuelHeads E) (X : FixHeads E)
    (body : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b R,
    (E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F (X.pair P (P.lit a) (P.lit b))) →
    (∀ {y hy : Expr ζ 0 0} {a' b' : Nat}, a' < a →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ y ≡ X.pair P (P.lit a') (P.lit b') : X.sig P) →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ hy : F.ltApp P (X.mu P y) (X.mu P (X.pair P (P.lit a) (P.lit b)))) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y, hy]) ≡ P.lit (f a' b') : P.nat) →
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap body ([P.lit a, P.lit b, R]) ≡ P.lit (f a b) : P.nat

/-! ### Evaluation lemmas -/

theorem fix_cdite_reduce {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X) {p d x y : Expr ζ 0 0} {val : Bool}
    (hRed : Reduces P L p d val)
    (hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ p : prop)
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x : P.nat)
    (hy : E[(.nil : Ctx ζ 0 0 0)] ⊢ y : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ L.cditeNat P p d x y ≡ (if val then x else y) : P.nat := by
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ konst p x : arrow p P.nat := by
    simpa using inst2 hFix.constLamType hp hx
  have hnotp : E[(.nil : Ctx ζ 0 0 0)] ⊢ L.not p : prop := by
    simpa using inst1 hFix.notType hp
  have he : E[(.nil : Ctx ζ 0 0 0)] ⊢ konst (L.not p) y : arrow (L.not p) P.nat := by
    simpa using inst2 hFix.constLamType hnotp hy
  obtain ⟨w0, hw0, c1⟩ := hRed ht he
  cases val with
  | true =>
    simp only [ite_true] at hw0 c1 ⊢
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (konst p x) w0 ≡ x : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta hp hx (by simpa using hw0)
    exact c1.trans c2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hw0 c1 ⊢
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (konst (L.not p) y) w0 ≡ y : P.nat := by
      simpa [Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using inst3 hFix.constBeta hnotp hy (by simpa using hw0)
    exact c1.trans c2

theorem fix_ifTrue_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    {t x y : Expr ζ 0 0} {val : Bool} {m n : Nat}
    (ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ t ≡ Bl.lit val : Bl.bool)
    (hx : E[(.nil : Ctx ζ 0 0 0)] ⊢ x ≡ P.lit m : P.nat)
    (hy : E[(.nil : Ctx ζ 0 0 0)] ⊢ y ≡ P.lit n : P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L t x y ≡ P.lit (if val then m else n) : P.nat := by
  have htrue : E[(.nil : Ctx ζ 0 0 0)] ⊢ Bl.lit true : Bl.bool := by
    simpa [Bools.lit] using inst0 hFix.trueType
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eqApp Bl.bool t (Bl.lit true) ≡
      X.eqApp Bl.bool (Bl.lit val) (Bl.lit true) : prop := by
    simpa using inst2 hFix.eqBoolType ht htrue
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ X.decEqBool t (Bl.lit true) ≡
      ap₂ X.decEqBool (Bl.lit val) (Bl.lit true) : L.dec (X.eqApp Bl.bool t (Bl.lit true)) := by
    simpa using inst2 hFix.decEqBoolType ht htrue
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L t x y ≡
      X.ifTrue P Bl L (Bl.lit val) x y : P.nat := by
    simpa [FixHeads.ifTrue] using inst4 hFix.cditeCongr hp (by simpa using hd) hx.left hy.left
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.ifTrue P Bl L (Bl.lit val) x y ≡
      (if (val == true) then x else y) : P.nat :=
    fix_cdite_reduce hFix (hdb val true) hp.symm.left hx.left hy.left
  cases val with
  | true =>
    simp only [beq_self_eq_true, ite_true] at c2 ⊢
    exact c1.trans (c2.trans hx)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at c2 ⊢
    exact c1.trans (c2.trans hy)

theorem fix_go_succ {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X) {G s : Expr ζ 0 0}
    (hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F)
    (hs : E[(.nil : Ctx ζ 0 0 0)] ⊢ s : X.sig P)
    (k : Nat) {q : Expr ζ 0 0}
    (hq : E[(.nil : Ctx ζ 0 0 0)] ⊢ q : F.ltApp P (X.mu P s) (P.lit (k + 1))) :
    ∃ R : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F s) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit (k + 1)) s q ≡ ap G ([s, R]) : P.nat) ∧
      ∀ {y1 y2 r : Expr ζ 0 0},
        (E[(.nil : Ctx ζ 0 0 0)] ⊢ y1 ≡ y2 : X.sig P) →
        (E[(.nil : Ctx ζ 0 0 0)] ⊢ r : F.ltApp P (X.mu P y1) (X.mu P s)) →
        ∃ q' : Expr ζ 0 0,
          (E[(.nil : Ctx ζ 0 0 0)] ⊢ q' : F.ltApp P (X.mu P y2) (P.lit k)) ∧
          (E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y1, r]) ≡ X.fixGo P G (P.lit k) y2 q' : P.nat) := by
  have hq' : E[(.nil : Ctx ζ 0 0 0)] ⊢ q :
      (F.ltApp P (X.mu P (v (k := 3) 2)) (P.S (v 1))).subst (σ3 G (P.lit k) s) := by
    simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hq
  let R := X.recursion P F G (P.lit k) s q
  have hR : E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F s := by
    simpa [R] using inst4 hFix.recursionType hG (P.litTy k) hs hq'
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit (k + 1)) s q ≡ ap G ([s, R]) : P.nat := by
    have h := inst4 hFix.goStep hG (P.litTy k) hs hq'
    simpa [R, Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using h
  refine ⟨R, hR, c1, ?_⟩
  intro y1 y2 r hy hr
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.descentApp P (P.lit k) s q y1 r :
      F.ltApp P (X.mu P y1) (P.lit k) := by
    have h := inst5 hFix.recProofType (P.litTy k) hs
      (by simpa [Peano.lit, numeral, Expr.subst_app, Expr.subst_lam, Expr.subst_forallE, Expr.subst_var] using hq) hy.left (by simpa using hr)
    simpa using h
  have hlt' : E[(.nil : Ctx ζ 0 0 0)] ⊢ F.ltApp P (X.mu P y1) (P.lit k) ≡
      F.ltApp P (X.mu P y2) (P.lit k) : prop := by
    simpa using inst2 hFix.ltCongr hy (P.litTy k)
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y1, r]) ≡
      X.fixGo P G (P.lit k) y1 (X.descentApp P (P.lit k) s q y1 r) : P.nat := by
    have h := inst6 hFix.recursionBeta hG (P.litTy k) hs hq' hy.left (by simpa using hr)
    simpa [R] using h
  have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      X.fixGo P G (P.lit k) y1 (X.descentApp P (P.lit k) s q y1 r) ≡
      X.fixGo P G (P.lit k) y2 (X.descentApp P (P.lit k) s q y1 r) : P.nat := by
    simpa using inst4 hFix.goCongr hG (P.litTy k) hy (by simpa using hd)
  exact ⟨X.descentApp P (P.lit k) s q y1 r, Defeq.defeqDF hlt' hd, c2.trans c3⟩

theorem fix_go_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {G body : Expr ζ 0 0} {f : Nat → Nat → Nat}
    (hFix : FixSch P Bl L F X)
    (hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F)
    (hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.stepLam P F G ≡ body : X.stepTy P F)
    (hbody : BodyEval P F X body f) :
    ∀ k a b (q : Expr ζ 0 0), a < k →
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ q : F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (P.lit k)) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ X.fixGo P G (P.lit k) (X.pair P (P.lit a) (P.lit b)) q ≡
        P.lit (f a b) : P.nat := by
  intro k
  induction k with
  | zero => intro a _ _ ha; omega
  | succ k ih =>
    intro a b q ha hq
    have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.pair P (P.lit a) (P.lit b) : X.sig P := by
      simpa using inst2 hFix.pairCongr (P.litTy a) (P.litTy b)
    obtain ⟨R, hR, c1, hrec⟩ := fix_go_succ hFix hG hp k hq
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap G ([X.pair P (P.lit a) (P.lit b), R]) : P.nat := by
      simpa using inst4 hFix.stepBeta hG (P.litTy a) (P.litTy b) (by simpa using hR)
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap body ([P.lit a, P.lit b, R]) : P.nat := by
      simpa using inst4 hFix.stepCongr hstep (P.litTy a) (P.litTy b) (by simpa using hR)
    have c4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap body ([P.lit a, P.lit b, R]) ≡ P.lit (f a b) : P.nat :=
      hbody a b R hR fun ha' hy hr =>
        let ⟨q', hq', c⟩ := hrec hy hr
        c.trans (ih _ _ q' (by omega) hq')
    exact c1.trans (c2.symm.trans (c3.trans c4))

theorem fix_eager_lit {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E}
    (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    (hbeq : BoolEq P Bl X.beq (· == ·)) :
    ∀ k : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit k) ≡ P.lit k : P.nat := by
  intro k
  have hβ : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ X.beq (P.lit k) (P.lit k) ≡ Bl.lit true : Bl.bool := by
    simpa using hbeq k k
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit k) ≡
      X.ifTrue P Bl L (ap₂ X.beq (P.lit k) (P.lit k)) (P.lit k) (P.lit k) : P.nat := by
    simpa using inst1 hFix.eagerUnfold (P.litTy k)
  have c2 := fix_ifTrue_eval hFix hdb hβ (P.litTy k) (P.litTy k)
  simp only [ite_true] at c2
  exact c1.trans c2

/-- Transport the fuel of a typed loop application using its actual function type.
The dependent result of the first application is converted before applying the pair. -/
private theorem fuel_congr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {f k k' s T K : Expr ζ 0 0}
    (h : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (.app f k) s : T)
    (hk : E[(.nil : Ctx ζ 0 0 0)] ⊢ k ≡ k' : K) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (.app f k) s ≡ .app (.app f k') s : T := by
  obtain ⟨A, B, hfk, hs, hT⟩ := h.app_inv
  obtain ⟨D, C, hf, hd, hAB⟩ := hfk.app_inv
  have hk' := (Defeq.uniqTy hE .nil hk.left hd).conv hk
  obtain ⟨_, hpi⟩ := hf.regular
  obtain ⟨⟨_, hD⟩, ⟨_, hC⟩⟩ := hpi.forallE_inv
  have hfn := hAB.symm.conv (Defeq.appDF hD hC hf hk' (hC.inst_congr hk'))
  obtain ⟨_, hpi'⟩ := hfk.regular
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hpi'.forallE_inv
  exact hT.symm.conv (Defeq.appDF hA hB hfn hs (hB.inst_congr hs))

/-- The arithmetic descent in `BodyEval` keeps every demanded call above zero fuel.
The callback accepts a proof of decrease without using it to infer a numerical bound. -/
theorem fix_loop_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {G body : Expr ζ 0 0} {f : Nat → Nat → Nat}
    (hFix : FixSch P Bl L F X)
    (hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F)
    (hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.stepLam P F G ≡ body : X.stepTy P F)
    (hbody : BodyEval P F X body f) :
    ∀ k a b, a < k →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (X.fixLoop P F G (P.lit k))
        (X.pair P (P.lit a) (P.lit b)) ≡ P.lit (f a b) : P.nat := by
  intro k
  induction k with
  | zero => intro a _ ha; omega
  | succ k ih =>
    intro a b ha
    let s := X.pair P (P.lit a) (P.lit b)
    have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ s : X.sig P := by
      simpa [s] using inst2 hFix.pairCongr (P.litTy a) (P.litTy b)
    let R := X.fixCall P F (X.fixLoop P F G (P.lit k)) s
    have hR : E[(.nil : Ctx ζ 0 0 0)] ⊢ R : X.recTy P F s := by
      simpa [R] using inst3 hFix.callType hG (P.litTy k) hp
    have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (X.fixLoop P F G (P.lit (k + 1))) s ≡
        ap G ([s, R]) : P.nat := by
      simpa [R, Peano.lit, numeral, Expr.subst_app] using inst3 hFix.loopStep hG (P.litTy k) hp
    have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap G ([X.pair P (P.lit a) (P.lit b), R]) : P.nat := by
      simpa using inst4 hFix.stepBeta hG (P.litTy a) (P.litTy b) (by simpa [s] using hR)
    have c3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap (X.stepLam P F G) ([P.lit a, P.lit b, R]) ≡
        ap body ([P.lit a, P.lit b, R]) : P.nat := by
      simpa using inst4 hFix.stepCongr hstep (P.litTy a) (P.litTy b) (by simpa [s] using hR)
    refine c1.trans (c2.symm.trans (c3.trans (hbody a b R hR ?_)))
    intro y hy a' b' hlt heq hpr
    have next : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap R ([y, hy]) ≡
        .app (X.fixLoop P F G (P.lit k)) (X.pair P (P.lit a') (P.lit b')) : P.nat := by
      simpa [R, Expr.subst_app] using inst5 hFix.callBeta hG (P.litTy k) hp heq hpr
    exact next.trans (ih a' b' (by omega))

theorem fix_eval {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {L : LogicHeads E}
    {F : FuelHeads E} {X : FixHeads E} {op G body : Expr ζ 0 0} {f : Nat → Nat → Nat}
    (hE : EnvWF E) (hFix : FixSch P Bl L F X)
    (hdb : ∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v))
      (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v))
    (hbeq : BoolEq P Bl X.beq (· == ·))
    (hUnf : UnfoldSch P F X op G body)
    (hbody : BodyEval P F X body f) :
    NatEq P op f := by
  intro a b
  have hG : E[(.nil : Ctx ζ 0 0 0)] ⊢ G : X.funTy P F := inst0 hUnf.funType
  have hs : E[(.nil : Ctx ζ 0 0 0)] ⊢ X.eagerApp (P.lit (a + 1)) ≡ P.lit (a + 1) : P.nat :=
    fix_eager_lit hFix hdb hbeq (a + 1)
  have unfoldOp : E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ op (P.lit a) (P.lit b) ≡
      .app (X.fixLoop P F G (X.eagerApp (P.lit (a + 1)))) (X.pair P (P.lit a) (P.lit b)) : P.nat := by
    simpa [Peano.lit, numeral, Expr.subst_app] using inst2 hUnf.unfold (P.litTy a) (P.litTy b)
  have loop := fix_loop_eval hFix hG (inst0 hUnf.step) hbody (a + 1) a b (Nat.lt_succ_self a)
  exact unfoldOp.trans ((fuel_congr hE unfoldOp.right hs).trans loop)

end Model.Native
