import Layered.Check.InductiveBridge

/-!
# Substitution under written query binders

A query may instantiate its result with a value that refers to enclosing
binders. Separate the syntax of a reading from the local typing judgment
so the value can be weakened without allocating intermediate arena nodes.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms Leap.EndStatement Layered.Nbe
open Metalean Metalean.Checker.Value

namespace Layered.Check

open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toLeft substEquiv_lift substEquiv_extend canonicalProjTerm_typing_inv)

/-- The syntactic part of a reading, independent of arena handles and of the
choice of local definitions. Projection typing will follow from typing the
substituted expression in its destination context. -/
private inductive RawReading (L : LogicalWorld) :
    {k : Nat} → (U32 → Option (Var k)) → RawTerm → Expr L.ζ L.ps.length k → Prop where
  | bound {k φ i} (hi : i < k) : RawReading L (k := k) φ (.bound i) (.var ⟨k - 1 - i, by omega⟩)
  | free {k φ fv v} : φ fv = some v → RawReading L (k := k) φ (.free fv) (.var v)
  | sort {k φ l u} : UnivDenotes L.srcLevels L.ps L.hnodup l u → RawReading L (k := k) φ (.sort l) (.sort u)
  | const {k φ nm us ls occ rc t} :
      L.B.resolve nm = some occ → L.B.coord occ = some rc →
      List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us ls →
      denoteCoord L.E L.B rc ls = some t → RawReading L (k := k) φ (.const nm us) t.wkClosed
  | natLit {k φ a t} : litN L.E L.B a = some t → RawReading L (k := k) φ (.natLit a) t.wkClosed
  | strLit {k φ a t} : litS L.E L.B a = some t → RawReading L (k := k) φ (.strLit a) t.wkClosed
  | byteArrayLit {k φ a t} : litB L.E L.B a = some t → RawReading L (k := k) φ (.byteArrayLit a) t.wkClosed
  | app {k φ f a f' a'} : RawReading L (k := k) φ f f' → RawReading L φ a a' →
      RawReading L φ (.app f a) (.app f' a')
  | lam {k φ t b t' b'} : RawReading L (k := k) φ t t' → RawReading L (liftFree φ) b b' →
      RawReading L φ (.lam t b) (.lam t' b')
  | pi {k φ t b t' b'} : RawReading L (k := k) φ t t' → RawReading L (liftFree φ) b b' →
      RawReading L φ (.pi t b) (.forallE t' b')
  | letE {k φ t v b t' v' b' nd} : RawReading L (k := k) φ t t' → RawReading L φ v v' →
      RawReading L (liftFree φ) b b' → RawReading L φ (.letE t v b nd) (.letE t' v' b')
  | proj {ι : IndSig} {η : Head L.ζ (.inductive ι)}
      {k φ owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      L.B.resolve owner = some occ → L.B.coord occ = some (.ind η sSort) →
      L.B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx.val, hlt⟩) →
      RawReading L (k := k) φ s s' →
      StageOwnerOK .all η →
      TelescopeProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx.val, hlt⟩ →
      PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi ls d idx.val →
      RawReading L φ (.proj owner idx s)
        (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

private theorem rawReading_of_denotes {L : LogicalWorld} {k n : Nat}
    {Ξ : LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)}
    {e : U32} {x : Expr L.ζ L.ps.length k} {r : RawTerm}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e x)
    (hp : ExprProjTeleOK L.E L.B L.nodes e x) (hr : RawTermDenotes L.nodes e r) :
    RawReading L φ r x := by
  induction hd generalizing r with
  | bound hlt h =>
    cases hr with
    | bound c =>
      rw [h] at c; cases c
      exact .bound hlt
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | free h hf =>
    cases hr with
    | free c =>
      rw [h] at c; cases c
      exact .free hf
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | sort h hu =>
    cases hr with
    | sort c =>
      rw [h] at c; cases c
      exact .sort hu
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | const h h1 h2 h3 h4 =>
    cases hr with
    | const c =>
      rw [h] at c; cases c
      exact .const h1 h2 h3 h4
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit h h1 =>
    cases hr with
    | natLit c =>
      rw [h] at c; cases c
      exact .natLit h1
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit h h1 =>
    cases hr with
    | strLit c =>
      rw [h] at c; cases c
      exact .strLit h1
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | byteArrayLit h h1 =>
    cases hr with
    | byteArrayLit c =>
      rw [h] at c; cases c
      exact .byteArrayLit h1
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | app h _ _ ia ib =>
    cases hr with
    | app c ha hb =>
      rw [h] at c; cases c
      have p := exprProjTeleOK_app_inv h hp
      exact .app (ia p.1 ha) (ib p.2 hb)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | lam h _ _ ia ib =>
    cases hr with
    | lam c ha hb =>
      rw [h] at c; cases c
      have p := exprProjTeleOK_lam_inv h hp
      exact .lam (ia p.1 ha) (ib p.2 hb)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | pi h _ _ ia ib =>
    cases hr with
    | pi c ha hb =>
      rw [h] at c; cases c
      have p := exprProjTeleOK_pi_inv h hp
      exact .pi (ia p.1 ha) (ib p.2 hb)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | letE h _ _ _ it iv ib =>
    cases hr with
    | letE c ht hv hb =>
      rw [h] at c; cases c
      have p := exprProjTeleOK_letE_inv h hp
      exact .letE (it p.1 ht) (iv p.2.1 hv) (ib p.2.2 hb)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | proj h hres hco hdec hc hlt hfi _ _ hok hgp ihs =>
    cases hr with
    | proj c hs =>
      rw [h] at c; cases c
      have p := exprProjTeleOK_proj_inv h hres hco hdec hp
      exact .proj hres hco hdec hc hlt hfi (ihs p.1 hs) hok hgp p.2
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem RawReading.denotes {L : LogicalWorld} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : LocalContext L.ζ L.ps.length k n} {sub : Subst L.ζ L.ps.length k n}
    {φ : U32 → Option (Var k)} {e : U32} {x : Expr L.ζ L.ps.length k} {r : RawTerm}
    {T : Expr L.ζ L.ps.length n}
    (read : RawReading L φ r x) (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ)
    (hsub : SubstEquiv L.E Γ sub Ξ.letSubst) (hr : RawTermDenotes L.nodes e r)
    (hty : L.E[Γ] ⊢ x.subst sub : T) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e x ∧
    ExprProjTeleOK L.E L.B L.nodes e x := by
  induction read generalizing n Γ e T with
  | bound hi =>
    obtain ⟨_, h, rfl⟩ := rtd_bound_inv hr
    exact ⟨.bound hi h, .bound h⟩
  | free hf => cases hr with | free h => exact ⟨.free h hf, .free h⟩
  | sort hu => cases hr with | sort h => exact ⟨.sort h hu, .sort h⟩
  | const h1 h2 h3 h4 =>
    obtain ⟨_, h, rfl⟩ := rtd_const_inv hr
    exact ⟨.const h h1 h2 h3 h4, .const h⟩
  | natLit h1 =>
    obtain ⟨_, h, rfl⟩ := rtd_natLit_inv hr
    exact ⟨.natLit h h1, .natLit h⟩
  | strLit h1 => cases hr with | strLit h => exact ⟨.strLit h h1, .strLit h⟩
  | byteArrayLit h1 =>
    obtain ⟨_, h, rfl⟩ := rtd_byteArrayLit_inv hr
    exact ⟨.byteArrayLit h h1, .byteArrayLit h⟩
  | app _ _ ihf iha =>
    cases hr with | app h hf ha =>
    obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
    obtain ⟨df, pf⟩ := ihf hΓ hctx hsub hf hfTy
    obtain ⟨da, pa⟩ := iha hΓ hctx hsub ha haTy
    exact ⟨.app h df da, .app h pf pa⟩
  | @lam _ _ _ _ t' b' _ _ iht ihb =>
    cases hr with | lam h ht hb =>
    obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
    have ⟨_, hPiTy⟩ := hEq.right
    have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
    obtain ⟨htDen, pt⟩ := iht hΓ hctx hsub ht htSort
    have htSubLet : L.E[Γ] ⊢ t'.subst sub ≡ t'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub htSort
    have hΓ' : L.E[Γ.snoc (t'.subst sub)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
    have hctx' : CtxEquiv L.E (Ξ.snocVar t').toCtx (Γ.snoc (t'.subst sub)) :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx htSubLet.symm))
    have hsub' : SubstEquiv L.E (Γ.snoc (t'.subst sub)) sub.lift (Ξ.snocVar t').letSubst :=
      substEquiv_lift hsub
    obtain ⟨db, pb⟩ := ihb hΓ' hctx' hsub' hb hbTy
    exact ⟨.lam h htDen db, .lam h pt pb⟩
  | @pi _ _ _ _ t' b' _ _ iht ihb =>
    cases hr with | pi h ht hb =>
    have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
    obtain ⟨htDen, pt⟩ := iht hΓ hctx hsub ht htSort
    have htSubLet : L.E[Γ] ⊢ t'.subst sub ≡ t'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub htSort
    have hΓ' : L.E[Γ.snoc (t'.subst sub)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
    have hctx' : CtxEquiv L.E (Ξ.snocVar t').toCtx (Γ.snoc (t'.subst sub)) :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx htSubLet.symm))
    have hsub' : SubstEquiv L.E (Γ.snoc (t'.subst sub)) sub.lift (Ξ.snocVar t').letSubst :=
      substEquiv_lift hsub
    obtain ⟨db, pb⟩ := ihb hΓ' hctx' hsub' hb hbSort
    exact ⟨.pi h htDen db, .pi h pt pb⟩
  | @letE _ _ _ _ _ t' v' b' _ _ _ _ iht ihv ihb =>
    cases hr with | letE h ht hv hb =>
    obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ
    obtain ⟨htDen, pt⟩ := iht hΓ hctx hsub ht htSort
    obtain ⟨hvDen, pv⟩ := ihv hΓ hctx hsub hv hvTy
    have hvSubLet : L.E[Γ] ⊢ v'.subst sub ≡ v'.subst Ξ.letSubst : t'.subst sub :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hvTy
    have hbSub : L.E[Γ] ⊢ b'.subst (sub.extend (v'.subst sub)) : r := by
      simpa [Leap.SessionTheory.subst_lift_inst] using hbInst
    have hsub' : SubstEquiv L.E Γ (sub.extend (v'.subst sub)) (Ξ.snocLet t' v').letSubst :=
      substEquiv_extend hsub hvSubLet
    obtain ⟨db, pb⟩ := ihb hΓ hctx hsub' hb hbSub
    exact ⟨.letE h htDen hvDen db, .letE h pt pv pb⟩
  | @proj ι η _ _ _ _ _ s' occ sSort c hi ls v ps_raw fieldIdx d
      hres hco hdec hc hlt hfi _ hok hgp hpt ihs =>
    cases hr with | proj h hs =>
    rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty
    obtain ⟨hps_sub, hs_sub⟩ := canonicalProjTerm_typing_inv L.hE hty
    obtain ⟨hsDen, ps⟩ := ihs hΓ hctx hsub hs hs_sub
    have hps_eq : ∀ p, L.E[Γ] ⊢ (ps_raw p).subst sub ≡ (ps_raw p).subst Ξ.letSubst :
        (L.E.get η).block.paramType ls (fun q => (ps_raw q).subst sub) p := fun p =>
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub (hps_sub p)
    have hindEq : L.E[Γ] ⊢ .ind η sSort ls (fun p => (ps_raw p).subst sub) hi.elim ≡
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim :
        .sort (L.E.get η).block.level{ls} :=
      Defeq.indDF hps_eq (fun i => hi.elim i)
    have hs_let_sub : L.E[Γ] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst sub) hi.elim :=
      (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hs_sub).right
    have hs_let : L.E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim :=
      ctxEquiv_toLeft hctx (Defeq.defeqDF hindEq hs_let_sub)
    exact ⟨.proj h hres hco hdec hc hlt hfi hsDen hs_let hok hgp,
      .proj h hres hco hdec hc hlt hfi ps hpt⟩

private def FreeImages (L : LogicalWorld) {k m : Nat} (φ : U32 → Option (Var k))
    (ψ : U32 → Option (Var m)) (σ : Subst L.ζ L.ps.length k m) : Prop :=
  ∀ fv i, φ fv = some i → ∃ j, ψ fv = some j ∧ σ i = .var j

private theorem FreeImages.lift {L : LogicalWorld} {k m : Nat} {φ : U32 → Option (Var k)}
    {ψ : U32 → Option (Var m)} {σ : Subst L.ζ L.ps.length k m}
    (h : FreeImages L φ ψ σ) : FreeImages L (liftFree φ) (liftFree ψ) σ.lift := by
  intro fv i hi
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨l, hl, he⟩ := h fv j hj
  exact ⟨l.castSucc, by simp [liftFree, hl], by rw [Subst.lift_castSucc, he, Expr.var_wk]⟩

private def ShiftImages (L : LogicalWorld) {k m : Nat} (cut : Nat)
    (σ : Subst L.ζ L.ps.length k m) : Prop :=
  ∀ i (hi : i < k), ∃ j, j = (if i < cut then i else i + 1) ∧
    ∃ hj : j < m, σ ⟨k - 1 - i, by omega⟩ = .var ⟨m - 1 - j, by omega⟩

private theorem ShiftImages.lift {L : LogicalWorld} {k m cut : Nat}
    {σ : Subst L.ζ L.ps.length k m} (h : ShiftImages L cut σ) :
    ShiftImages L (cut + 1) σ.lift := by
  intro i hi
  cases i with
  | zero =>
    refine ⟨0, by simp, Nat.zero_lt_succ _, ?_⟩
    simpa only [Nat.add_sub_cancel, Nat.sub_zero, Fin.last] using Subst.lift_last σ
  | succ i =>
    obtain ⟨j, hj, hm, eq⟩ := h i (by omega)
    refine ⟨j + 1, by rw [hj]; split <;> split <;> omega, by omega, ?_⟩
    rw [show (⟨k + 1 - 1 - (i + 1), by omega⟩ : Var (k + 1)) =
      (⟨k - 1 - i, by omega⟩ : Var k).castSucc from Fin.ext (by simp; omega),
      Subst.lift_castSucc, eq, Expr.var_wk]
    exact congrArg Expr.var (Fin.ext (by simp; omega))

private theorem RawReading.shift {L : LogicalWorld} {k : Nat} {φ : U32 → Option (Var k)}
    {r : RawTerm} {x : Expr L.ζ L.ps.length k} (h : RawReading L φ r x)
    {m cut : Nat} {ψ : U32 → Option (Var m)} {σ : Subst L.ζ L.ps.length k m}
    (hf : FreeImages L φ ψ σ) (hb : ShiftImages L cut σ) :
    RawReading L ψ (r.shift cut 1) (x.subst σ) := by
  induction h generalizing m cut with
  | @bound k φ i hi =>
    obtain ⟨_, rfl, hj, eq⟩ := hb i hi
    rw [Expr.subst_var, eq, RawTerm.shift]
    exact .bound hj
  | free h =>
    obtain ⟨_, hj, eq⟩ := hf _ _ h
    rw [Expr.subst_var, eq]
    exact .free hj
  | sort h => exact .sort h
  | const h1 h2 h3 h4 => rw [Expr.wkClosed_subst]; exact .const h1 h2 h3 h4
  | natLit h => rw [Expr.wkClosed_subst]; exact .natLit h
  | strLit h => rw [Expr.wkClosed_subst]; exact .strLit h
  | byteArrayLit h => rw [Expr.wkClosed_subst]; exact .byteArrayLit h
  | app _ _ ia ib => exact .app (ia hf hb) (ib hf hb)
  | lam _ _ ia ib => exact .lam (ia hf hb) (ib hf.lift hb.lift)
  | pi _ _ ia ib => exact .pi (ia hf hb) (ib hf.lift hb.lift)
  | letE _ _ _ it iv ib => exact .letE (it hf hb) (iv hf hb) (ib hf.lift hb.lift)
  | proj h1 h2 h3 h4 h5 h6 _ h7 h8 h9 ih =>
    rw [canonicalProjTerm_subst]
    exact .proj h1 h2 h3 h4 h5 h6 (ih hf hb) h7 h8 h9

private theorem RawReading.wk {L : LogicalWorld} {k : Nat} {φ : U32 → Option (Var k)}
    {r : RawTerm} {x : Expr L.ζ L.ps.length k} (h : RawReading L φ r x) :
    RawReading L (liftFree φ) (r.shift 0 1) x.wk := by
  rw [Expr.wk, Expr.wkFrom, ← Expr.subst_vars]
  apply h.shift
  · intro fv i hi
    exact ⟨i.castSucc, by simp [liftFree, hi], by simp only [Ren.wkFrom_of_lt i i.isLt]⟩
  · intro i hi
    refine ⟨i + 1, by simp, by omega, ?_⟩
    dsimp only
    rw [Ren.wkFrom_of_lt _ (by simp; omega)]
    exact congrArg Expr.var (Fin.ext (by simp; omega))

private theorem shift_add_one (r : RawTerm) (c d : Nat) :
    (r.shift c d).shift c 1 = r.shift c (d + 1) := by
  induction r generalizing c with
  | bound i =>
    simp only [RawTerm.shift]
    by_cases h : i < c
    · simp [h]
    · simp [h, show ¬ i + d < c by omega, Nat.add_assoc]
  | _ => simp [RawTerm.shift, *]

private theorem rawSubstSucc (i d : Nat) (v : RawTerm) :
    (RawTerm.bound (i + 1)).substOne v (d + 1) = ((RawTerm.bound i).substOne v d).shift 0 1 := by
  rcases Nat.lt_trichotomy i d with h | rfl | h
  · simp [RawTerm.substOne, RawTerm.substBlock, RawTerm.shift, h]
  · simp [RawTerm.substOne, RawTerm.substBlock, shift_add_one]
  · have ge : ¬ i < d := by omega
    have big : ¬ i - d < 1 := by omega
    simp [RawTerm.substOne, RawTerm.substBlock, RawTerm.shift, ge, big, Nat.sub_add_cancel (show 1 ≤ i by omega)]

private def SubstImages (L : LogicalWorld) {k m : Nat} (ψ : U32 → Option (Var m))
    (v : RawTerm) (d : Nat) (σ : Subst L.ζ L.ps.length k m) : Prop :=
  ∀ i (hi : i < k), RawReading L ψ ((RawTerm.bound i).substOne v d) (σ ⟨k - 1 - i, by omega⟩)

private theorem SubstImages.lift {L : LogicalWorld} {k m d : Nat} {ψ : U32 → Option (Var m)}
    {v : RawTerm} {σ : Subst L.ζ L.ps.length k m} (h : SubstImages L ψ v d σ) :
    SubstImages L (liftFree ψ) v (d + 1) σ.lift := by
  intro i hi
  cases i with
  | zero =>
    rw [show (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k by ext; simp, Subst.lift_last]
    simpa [RawTerm.substOne, RawTerm.substBlock, Fin.last] using
      RawReading.bound (L := L) (φ := liftFree ψ) (Nat.zero_lt_succ m)
  | succ i =>
    rw [show (⟨k + 1 - 1 - (i + 1), by omega⟩ : Var (k + 1)) =
      (⟨k - 1 - i, by omega⟩ : Var k).castSucc from Fin.ext (by simp; omega),
      Subst.lift_castSucc, rawSubstSucc]
    exact (h i (by omega)).wk

private theorem RawReading.subst {L : LogicalWorld} {k : Nat} {φ : U32 → Option (Var k)}
    {r : RawTerm} {x : Expr L.ζ L.ps.length k} (h : RawReading L φ r x)
    {m d : Nat} {v : RawTerm} {ψ : U32 → Option (Var m)} {σ : Subst L.ζ L.ps.length k m}
    (hf : FreeImages L φ ψ σ) (hb : SubstImages L ψ v d σ) :
    RawReading L ψ (r.substOne v d) (x.subst σ) := by
  induction h generalizing m d with
  | bound hi => exact hb _ hi
  | free h =>
    obtain ⟨_, hj, eq⟩ := hf _ _ h
    rw [Expr.subst_var, eq]
    exact .free hj
  | sort h => exact .sort h
  | const h1 h2 h3 h4 => rw [Expr.wkClosed_subst]; exact .const h1 h2 h3 h4
  | natLit h => rw [Expr.wkClosed_subst]; exact .natLit h
  | strLit h => rw [Expr.wkClosed_subst]; exact .strLit h
  | byteArrayLit h => rw [Expr.wkClosed_subst]; exact .byteArrayLit h
  | app _ _ ia ib => exact .app (ia hf hb) (ib hf hb)
  | lam _ _ ia ib => exact .lam (ia hf hb) (ib hf.lift hb.lift)
  | pi _ _ ia ib => exact .pi (ia hf hb) (ib hf.lift hb.lift)
  | letE _ _ _ it iv ib => exact .letE (it hf hb) (iv hf hb) (ib hf.lift hb.lift)
  | proj h1 h2 h3 h4 h5 h6 _ h7 h8 h9 ih =>
    rw [canonicalProjTerm_subst]
    exact .proj h1 h2 h3 h4 h5 h6 (ih hf hb) h7 h8 h9

private theorem RawReading.inst {L : LogicalWorld} {k : Nat} {φ : U32 → Option (Var k)}
    {r v : RawTerm} {x : Expr L.ζ L.ps.length (k + 1)} {y : Expr L.ζ L.ps.length k}
    (h : RawReading L (liftFree φ) r x) (hv : RawReading L φ v y) :
    RawReading L φ (r.substOne v 0) (x.inst y) := by
  apply h.subst
  · intro fv i hi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨j, hj, by rw [Subst.extend_castSucc]; rfl⟩
  · intro i hi
    cases i with
    | zero =>
      rw [show (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k by ext; simp, Subst.extend_last]
      simpa [RawTerm.substOne, RawTerm.substBlock, RawTerm.shift_zero] using hv
    | succ i =>
      rw [show (⟨k + 1 - 1 - (i + 1), by omega⟩ : Var (k + 1)) =
        (⟨k - 1 - i, by omega⟩ : Var k).castSucc from Fin.ext (by simp; omega), Subst.extend_castSucc]
      simpa [RawTerm.substOne, RawTerm.substBlock, Subst.id] using
        RawReading.bound (L := L) (φ := φ) (show i < k by omega)

/-- Substitution in a written query type can insert an open value below
further binders. Its loose indices are shifted by the insertion depth. -/
theorem query_subst_read {L : LogicalWorld} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {Ξ : LocalContext L.ζ L.ps.length k n}
    {sub : Subst L.ζ L.ps.length k n} {φ : U32 → Option (Var k)}
    {t' v' : Expr L.ζ L.ps.length k} {b' : Expr L.ζ L.ps.length (k + 1)}
    {v b w : U32} {rv rb : RawTerm} {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hv : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v')
    (hpv : ExprProjTeleOK L.E L.B L.nodes v v')
    (hb : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (Ξ.snocLet t' v') (liftFree φ) b b')
    (hpb : ExprProjTeleOK L.E L.B L.nodes b b')
    (hrv : RawTermDenotes L.nodes v rv) (hrb : RawTermDenotes L.nodes b rb)
    (hw : RawTermDenotes L.nodes w (rb.substOne rv 0))
    (hty : L.E[Γ] ⊢ (b'.inst v').subst sub : T) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w (b'.inst v') ∧
    ExprProjTeleOK L.E L.B L.nodes w (b'.inst v') :=
  ((rawReading_of_denotes hb hpb hrb).inst (rawReading_of_denotes hv hpv hrv)).denotes hΓ hctx hsub hw hty

end Layered.Check
