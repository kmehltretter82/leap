import Layered.Stateful.WorkerTypedP
import Layered.Check.QuoteSound
import Layered.Check.QueryRetry
import Layered.Check.QuerySubst

/-!
# Query Read-Back and Checker Soundness on Twin Bodies (`QueryQuoteSoundP`)

Lifts `Layered.Check.QuoteSound.{quote_sound, reduce_sound, infer_sound}` and
`Layered.Check.QuoteInv.checker_defeq_true` from pure source calls to legal `Twin.Body`
executions.

Used by `Layered.Stateful.QueryLoopP` on the general Twin route for `parse.query.answer`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Layered.Check Layered.Session
open Metalean Metalean.Checker.Value
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Stateful

/-! ### 1. Twin `nbe.Engine.quote` read-back soundness mutual induction -/

private def QuoteSoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn (some .full) en) G Δ en → OuterOKIn (some .full) rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

private def QuoteCallSoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn (some .full) en) G Δ en → OuterOKIn (some .full) rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

private def QuoteBodySoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn (some .full) en) G Δ en → OuterOKIn (some .full) rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuoteBody g en' G' Δ en.d.val a b e

private def QuoteLoopSoundSpecP (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine)},
    Inv (worldIn (some .full) en) G Δ en → OuterOKIn (some .full) rows en → e.val < termLen en.t.scope →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') => ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧
        e'.val < termLen en'.t.scope ∧
        AppSpineOver (engineWorld en') e e' ∧ ∀ g, MotiveQuoteLoop g en en' G' Δ en.d.val iter start e e'
    | .inr (r, en') => ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
        ∀ e', r ≠ .Ok e'

private def quoteSoundMemberSpec (o : Option InputId) (rows : U32 → Option env.Decl) (i : Fin 4)
    (x : QuoteIn i) (q : Cursor pureSignature) (out : QuoteResult i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre : Cursor pureSignature, q = pre ++ rest) ∧
  (AllReplies (LegalReply pureSessionProgram.closures o) q → LevelMapBaseOK (quoteInputTerms i x) →
    match i, x, out with
    | ⟨0, _⟩, x, out => QuoteSoundSpecP rows (fun e v => Knot.point x out (e, v))
    | ⟨1, _⟩, x, out => QuoteCallSoundSpecP rows (fun v e => Knot.point x out (v, e))
    | ⟨2, _⟩, x, out => QuoteBodySoundSpecP rows (fun e v w => Knot.point x out (e, v, w))
    | ⟨3, _⟩, x, out => QuoteLoopSoundSpecP rows (fun it e r s => Knot.point x out (it, e, r, s))
    | ⟨n + 4, h⟩, _, _ => absurd h (by omega))

private theorem workerQuoteSound_member0 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 0) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 0 x) (quoteMembers 0 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v a r inv outer read bound allows matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  by_cases overflow : i > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨fail, next⟩, failed, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨payload, rfl, _, _⟩ := fail_depth_limit_engine_eq failed
    have post := ReadbackPostIn.of_engine (outer.with_depths en.d depth)
      (EnginePost.of_failure (o := some payload) (inv.with_depths en.d depth))
    exact ⟨G, post.redepth (en := en) (z := depth) rfl rfl, (fun _ he => by cases he),
      fun _ _ he => by cases he⟩
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r₁, out₁⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨G', frame, hout, hm⟩ := (ih 1 _ q (r₁, out₁) mid call).2 legal flat
      (inv.with_depths en.d i) (outer.with_depths en.d i) read bound allows (Knot.point_self _ _)
    exact ⟨G', frame.redepth (en := en) (z := depth) rfl frame.d, hout,
      fun g e he => (hm g e he).of_world_eq (engineWorld_congr rfl rfl rfl rfl)⟩

private theorem workerQuoteSound_member2 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 2) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 2 x) (quoteMembers 2 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
  obtain ⟨xv, hxv, run⟩ := bind_lift_ok run
  obtain ⟨bb, hbb, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  by_cases hbt : bb = true
  · replace run := (evalWith_dite_pos hbt).symm.trans run
    have hlam : ∃ d σ body, a = .lam d σ body := by
      cases hrv with
      | lam _ _ => exact ⟨_, _, _, rfl⟩
      | neutral hv _ _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | byteArray hv _ | unused hv =>
        rw [hsv] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; cases hbt
    obtain ⟨⟨r0, en1⟩, mid, applyRun, run⟩ := bind_body_ok run
    obtain ⟨G1, hp1e, hout⟩ :=
      Knot.engine_apply_soundP (engineWorld en) o q legal hinv hrv hrx hbv hbx hav hax (bodyAt_of applyRun)
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r0 with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hvr
          (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) (Knot.point_self _ _)
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' _ hrepa hrepb htyped
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMA : MotiveApply W g Δ' a b vr :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.apply a b vr)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ := hMA.2 L hLA en.d.val Γ ρ f' x' hfrok hrig hloc hbv hbx hrepa hrepb htyped
        have hLV : WorldAgreesC W g (fun c => CValNames W.node vr c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMA.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          (htyped.imp fun T hT => (hEqR T hT).right)
        exact readsBack_trans hRB hEqR
      · intro D B' u x' hpi
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
  · replace run := (evalWith_dite_neg hbt).symm.trans run
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv
          cases hv
          exact hbt (Result.ok_injective hbb).symm
      · exact hpi
    obtain ⟨⟨r0, en1⟩, mid, instRun, run⟩ := bind_body_ok run
    obtain ⟨G1, hp1e, hout⟩ :=
      Knot.engine_instantiate_soundP (engineWorld en) o q legal hinv hrv hpi hrx hbv hbx hav hax (bodyAt_of instRun)
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    obtain ⟨_, cut⟩ := body_prefix _ _ instRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r0 with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hτr
          (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) (Knot.point_self _ _)
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' hlam
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
      · intro D B' u x' _ hrepa hpiTy hx'D hrepb
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMI : MotiveInst W g Δ' a b τ :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLI : WorldAgreesC W g (Form.inputNames W Δ' (.inst a b τ)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ :=
          (hMI.2 L hLI en.d.val Γ ρ D B' u hfrok hrig hloc hbv hbx hrepa hpiTy).1 x' hx'D (.inl hrepb)
        obtain ⟨_, v', _, hB, _⟩ := Defeq.forallE_ty_inv hpiTy
        have hBx : L.E[Γ] ⊢ B'.subst (Subst.id.extend x') : .sort v' := (Defeq.inst_congr hB hx'D).left
        have hLV : WorldAgreesC W g (fun c => CValNames W.node τ c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMI.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          ⟨_, (hEqR v' hBx).right⟩
        exact readsBackType_of_readsBack hRB hEqR

private theorem workerQuoteSound_member3 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 3) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 3 x) (quoteMembers 3 x) := by
  intro calls ih q result rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ iter en e start out hinv ho he hargs matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, e, start)).evalWith calls _ q = .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨next, iter1⟩, hnext, run⟩ := bind_lift_ok run
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · dsimp only at hge
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    refine ⟨G, ReadbackPostIn.refl hinv ho, he, .refl,
      fun g W T Δ' L _ _ _ _ _ _ _ k n Γ ρ Ξ φ sub _ pre rest hlen _ _ hpre => ?_⟩
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact hpre
  · dsimp only at hlt hs1 he1
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
    obtain ⟨w, hw, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, en1⟩, mid, quoteRun, run⟩ := bind_call_ok run
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val start
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hi2v : i2.val = start.val + iter.start.val := by
      have hsum := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
        (by simpa only [hi1v] using hw0)
      simpa only [hi1v] using hsum
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hm1⟩ :=
      (ih 0 _ q (r, en1) mid quoteRun).2 legal flat hinv ho hr0 hb0 ha0 (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q (r, en1) mid quoteRun).1
    have legalMid := allReplies_suffix (cut ▸ legal)
    cases r with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G1, hp1, hout1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, after, happ, run⟩ := bind_body_ok run
      have happSource := workerTerms_app_src ⟨hp1.outer.store, hp1.outer.levels, hp1.outer.inst⟩ legalMid happ
      unfold term.Terms.app at happSource
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .App e val)
        ⟨rf, ra, rfl, hrf, hra⟩ (fun _ hv => by cases hv) happSource
      have hp12 := hp1.trans hp2
      have hc2 : (engineWorld { en1 with t := t }).node e2 = some (.App e val) := Found.app hfd2
      obtain ⟨_, cut⟩ := body_prefix _ _ happ
      have legal := allReplies_suffix (cut ▸ legalMid)
      have hrec := (ih 3 _ after out rest (MBody.evalWith_call_ok run)).2 legal
        (flat.of_mapKeep (hp12.map arcGetMutLaw)) hp12.inv hp12.outer he2
        (G := G1) (iter := iter1) (start := start) ?_ (Knot.point_self _ _)
      · cases out with
        | inl p =>
          obtain ⟨en', e'⟩ := p
          obtain ⟨G2, hp3, h3, hsp3, hmL⟩ := hrec
          refine ⟨G2, hp12.trans hp3, h3, (AppSpineOver.app (hp3.wx.node _ _ hc2) .refl).trans hsp3,
            fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr pre rest hlen hrepR htyR hpre => ?_⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          obtain ⟨a0', rest', rfl⟩ : ∃ a0' rest', rest = a0' :: rest' := by
            cases rest with
            | nil => simp at hlen; omega
            | cons x xs => exact ⟨x, xs, rfl⟩
          obtain ⟨x0, hx0, hrep0⟩ := hrepR iter.start.val w0 a0 (Nat.le_refl _) hlt hw0 hr0
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx0
          subst hx0
          obtain ⟨Tall, hTall⟩ := htyR
          obtain ⟨⟨Tpa, hTpa⟩, -⟩ := applyArgs_typed_parts (f := .app pre a0') (args := rest') hTall
          obtain ⟨_, _, _, hat0, _⟩ := Defeq.app_inv hTpa
          have hcW : W.node e2 = some (.App e val) := hX2.node _ _ hc2
          have hlev2 : TermLevelsIn W Δ.params e2 := hlev.of_spine (hsp3.mono hX)
          have hargRB : ReadsBack L Γ Ξ φ sub val a0' :=
            hm1 g val rfl W T Δ' L hX1 hT1 hO (hL.of_sub fun c hc => by
                rcases hc with hc | hc
                · exact .inr ⟨iter.start.val, w0, a0, Nat.le_refl _, hlt, hw0, hr0, hc⟩
                · exact .inl hc)
              hps hu (hlev2.app_inv hcW).2 Γ ρ Ξ φ sub hfr a0' hrep0 ⟨_, hat0⟩
          have hRB2 : ReadsBack L Γ Ξ φ sub e2 (.app pre a0') :=
            readsBack_app (hL.nodesAgree e2 _ hcW) hpre hargRB
          have hd : ({ en1 with t := t } : nbe.Engine).d.val = en.d.val := by rw [hp12.d]
          refine hmL g W T Δ' L hX hT hO ?_ hps hu hlev Γ ρ Ξ φ sub (by rw [hd]; exact hfr) (.app pre a0') rest'
            (by simp only [List.length_cons] at hlen; rw [hs1, he1]; omega) ?_ ⟨Tall, hTall⟩ hRB2
          · refine hL.of_sub fun c hc => ?_
            rcases hc with hc | ⟨j, w', a', hj1, hj2, hw', hr', hcv⟩
            · exact .inl hc
            · rw [hs1] at hj1
              rw [he1] at hj2
              obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
              have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
              subst hwe
              have hae := Reads.functional (hr''.mono hp12.ext) hr'
              subst hae
              exact .inr ⟨j, w'', a'', by omega, hj2, hw'', hr'', hcv⟩
          · intro j w' a' hj1 hj2 hw' hr'
            rw [hs1] at hj1
            rw [he1] at hj2
            obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
            have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
            subst hwe
            have hae := Reads.functional (hr''.mono hp12.ext) hr'
            subst hae
            obtain ⟨x, hx, hrx⟩ := hrepR j w'' a'' (by omega) hj2 hw'' hr''
            refine ⟨x, ?_, hrx⟩
            rw [hs1]
            have hj' : j - iter.start.val = (j - (iter.start.val + 1)) + 1 := by omega
            rw [hj', List.getElem?_cons_succ] at hx
            exact hx
        | inr p =>
          obtain ⟨G2, hp3, h3, hne⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, hne⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

private theorem quote_below_succ {a : CVal} {n m : Nat}
    (h : a.Below n) (hm : m = n + 1) : a.Below m := by
  rw [hm]
  exact Physical.CVal.Below.mono (Nat.le_succ n) h

private theorem workerQuoteSound_binder {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {body : MBody pureSignature (Fin 4) QuoteIn QuoteResult (QuoteResult 1)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {slot : nbe.Val}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteSoundMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) (flat : LevelMapBaseOK en.t)
    (hinv : Inv (worldIn (some .full) en) G Δ en) (ho : OuterOKIn (some .full) rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hsv : (EngineRd en).slotVal v = some slot)
    (hshape : (∃ d σ b, a = .lam d σ b) ∨ IsPi a)
    (h : body.evalWith calls body.entry q = .ok ((r, en'), rest))
    (bodyEq : body = VerifierHoldsImpl.quoteBinderBody en v) :
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  rw [bodyEq] at h
  unfold VerifierHoldsImpl.quoteBinderBody at h
  obtain ⟨⟨r0, en1⟩, q₁, hld, h⟩ := bind_body_ok h
  have domain : LamDomainSpec (engineWorld en) (fun en v => bodyAt (Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
    Knot.engine_lam_domain_soundP (engineWorld en) o q legal
  obtain ⟨G1, hp1e, hdom⟩ := domain hinv hr hshape hb ha (bodyAt_of hld)
  obtain ⟨_, cut⟩ := body_prefix _ _ hld
  have legal := allReplies_suffix (cut ▸ legal)
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r0 with
  | Err _ =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
  | Ok val =>
    obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
    obtain ⟨⟨r1, en2⟩, q₂, hq, h⟩ := bind_call_ok h
    have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
    have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
    obtain ⟨G2, hp2, hout2, hmD⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).2 legal
      (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hDr hDb hDa (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).1
    have legal := allReplies_suffix (cut ▸ legal)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hout2, fun _ _ he => by cases he⟩
    | Ok val1 =>
      obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_lift_ok h
      obtain ⟨G3, hp3e, hxr, hGx⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
      have hp3 := ReadbackPostIn.of_engine hp2.outer hp3e
      have hp123 := hp12.trans hp3
      obtain ⟨i, hi, h⟩ := bind_lift_ok h
      obtain ⟨⟨res, en4⟩, q₃, hqb, h⟩ := bind_call_ok h
      obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
      have hd2 : en2.d = en.d := hp12.d
      have hiv : i.val = en.d.val + 1 := by
        rw [← Result.ok_injective hi]
        change (en3.d.wrapping_add 1#u32).val = _
        rw [hp3.d, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2,
          show (1#u32).val = 1 from rfl]
      have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
        .neutral (.rigid (by rw [hd2, hiv]; exact Nat.lt_succ_self _) (hDsc _ (quote_below_succ hb hiv)))
          (fun _ hm => nomatch hm)
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hmB⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).2 legal
        (flat.of_mapKeep (hp123.map arcGetMutLaw)) (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (quote_below_succ hb hiv) hxb hva hxa (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).1
      have legal := allReplies_suffix (cut ▸ legal)
      have hi1v : i1 = en3.d := by
        apply UScalar.eq_of_val_eq
        have h4 : en4.d = i := hp4.d
        rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
        omega
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      have hp1234 := hp123.trans hseg
      cases res with
      | Ok body =>
        obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
        obtain ⟨xv2, hxv2, h⟩ := bind_lift_ok h
        obtain ⟨bb, hbb, h⟩ := bind_lift_ok h
        have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
        have hlt2 : body.val < termLen en4.t.scope := hout4 body rfl
        obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
        obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
        obtain ⟨-, -, -, hsv2⟩ := view_val_spec hvw2 hxv2
        have hxv2e : xv2 = _ := Option.some.inj (hsv2.symm.trans (hp1234.ext.vals _ _ hsv))
        have hbbv : bb = true ↔ ∃ d σ b, a = .lam d σ b := by
          subst hxv2e
          exact view_lam_iff hr hsv (by cases xv2 <;> exact hbb)
        have hsem : ∀ (isLam : Bool) (E4 : nbe.Engine),
            engineWorld E4 = engineWorld en4 → ∀ (res : U32) (G5 : Ghost) (en5 : nbe.Engine),
            ReadbackPostIn (some .full) rows G4 Δ E4 en5 G5 →
            (engineWorld en5).node res = some (if isLam then .Lam val1 body 0#u32 0#u8 else .Pi val1 body 0#u32 0#u8) →
            (isLam = true ↔ ∃ d σ b, a = .lam d σ b) →
            ∀ g, MotiveQuote g en5 G5 Δ en.d.val a res := by
          intro isLam E4 hWE4 res G5 en5 hp5 hcn hlam g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr
            e hrep htyped
          obtain ⟨hX4, hT4⟩ := hp5.later hX hT
          have hX4' : WorldExtends (engineWorld en4) W := hWE4 ▸ hX4
          have hX3 : WorldExtends (engineWorld en3) W :=
            hseg.wx.trans (by
              have hw : worldIn (some .full) { en4 with d := i1, depth := en4.depth } = engineWorld en4 :=
                engineWorld_congr rfl rfl rfl rfl
              exact hw ▸ hX4')
          have hT3 : LocalTable.Grows G3.locals T := fun c i l hl => hT4 c i l (hseg.ghost.locals c i l hl)
          obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
          have hcW := hX.node _ _ hcn
          have hcL := hL.nodesAgree _ _ hcW
          have hfr0 := hfr
          obtain ⟨hΓ, hctx, hsub, hfa, hloc, hrig, hdk, hslot⟩ := hfr
          have hMD : MotiveDom W g Δ' a D := derives_sound hL.knownMatch (Evidence.derives_at hDev hX0 hT1 hO ha)
          have hLD : WorldAgreesC W g (Form.inputNames W Δ' (.dom a D)) L :=
            hL.of_sub fun c hc => by
              rcases hc with hc | hc
              · exact .inr hc
              · exact .inl hc
          have hfootD : ∀ c, CValNames W.node D c →
              CFootprint W g (fun c => CValNames W.node a c ∨ CCtxNames W.node Δ' c) c :=
            fun c hc => (hMD.1 c hc).of_sub fun c' hc' => by
              rcases hc' with hc' | hc'
              · exact .inr hc'
              · exact .inl hc'
          have hLDom : WorldAgreesC W g (fun c => CValNames W.node D c ∨ CCtxNames W.node Δ' c) L :=
            hL.mono fun c hc => by
              rcases hc with hc | hc
              · exact hfootD c hc
              · exact .ofKey (.inr hc)
          have hLB : WorldAgreesC W g (fun c => CValNames W.node a c ∨
              CValNames W.node (CVal.rigidVar en2.d.val D) c ∨ CCtxNames W.node Δ' c) L :=
            hL.mono fun c hc => by
              rcases hc with hc | hc | hc
              · exact .ofKey (.inl hc)
              · cases hc with
                | neuHead hh => cases hh with | rigid hr => exact hfootD c hr
                | neuSpine hm _ => cases hm
              · exact .ofKey (.inr hc)
          have hrepB : ∀ (Drep : Expr L.ζ L.ps.length n), RepC W L Γ ρ D Drep →
              RepC W L (Γ.snoc Drep) (ρ.extendRigid en.d.val) (CVal.rigidVar en2.d.val D) (.var (Fin.last n)) := by
            intro Drep hRepD
            rw [hd2]
            exact .neutral (h' := .var (Fin.last n)) (args' := [])
              (.rigid (by simp [VarMap.extendRigid, Layered.Nbe.extendRigid])
                (by rw [Metalean.Ctx.get_last]; exact repC_extendRigid Drep (hDsc _ hb) hRepD))
              rfl (fun i hi => absurd hi (by simp))
          cases isLam
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcL hcW
            have hnl : ¬ ∃ d σ b, a = .lam d σ b := fun h => by cases hlam.mpr h
            have hrep0 := hrep
            obtain ⟨D₀, B₀, rfl⟩ := repC_pi_shape (hshape.resolve_left hnl) hrep
            obtain ⟨T0, hT0⟩ := htyped
            obtain ⟨u0, v0, hD0, hB0, hT0inv⟩ := Defeq.forallE_ty_inv hT0
            obtain ⟨-, Drep, hRepD, hEqD⟩ :=
              hMD.2.1 L hLD en.d.val Γ ρ D₀ B₀ hΓ hrig hloc hb (.inl hrep0) ⟨u0, hD0⟩
            have hDD := hEqD u0 hD0
            obtain ⟨Dr', hdd, hdp, hde, -⟩ := hmD g val1 rfl W T Δ' L hX2 hT2 hO hLDom hps hu
              (hlev.pi_inv hcW).1 Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr0) Drep hRepD ⟨_, hDD.right⟩
            have hde' := hde _ hDD.right
            have hfr2 := QuoteFrame.snoc hfr0 hde'
            have hpiWk : (Expr.forallE D₀ B₀).wk = .forallE D₀.wk (B₀.wkFrom n) := by simp [Expr.wk]
            have hPiTy := Defeq.wk Drep (hT0inv.conv hT0)
            rw [hpiWk] at hPiTy
            have hx' : L.E[Γ.snoc Drep] ⊢ .var (Fin.last n) : D₀.wk := by
              have hv := hfr2.1.var (Fin.last n)
              rw [Metalean.Ctx.get_last] at hv
              exact Defeq.defeqDF (Defeq.wk Drep hDD).symm hv
            have hrepA : RepC W L (Γ.snoc Drep) (ρ.extendRigid en.d.val) a (.forallE D₀.wk (B₀.wkFrom n)) := by
              rw [← hpiWk]; exact repC_extendRigid Drep hb hrep0
            have hRBT := ((hmB g body rfl W T Δ' L hX4' hT4 hO hLB hps hu (hlev.pi_inv hcW).2 (Γ.snoc Drep)
              (ρ.extendRigid en.d.val) (Ξ.snocVar Dr') (liftFree φ) sub.lift (by rw [hiv]; exact hfr2)).2
              D₀.wk (B₀.wkFrom n) _ (.var (Fin.last n)) (hshape.resolve_left hnl) hrepA hPiTy hx' (hrepB Drep hRepD))
            rw [show (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ by
              rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀] at hRBT
            exact readsBack_pi hΓ hctx hsub hcL hDD hdd hdp hde' hRBT
          · simp only [↓reduceIte] at hcL hcW
            have hrep0 := hrep
            obtain ⟨D₀, B₀, rfl⟩ := repC_lam_shape (hlam.mp rfl) hrep
            obtain ⟨T0, hT0⟩ := htyped
            obtain ⟨B0T, hbodyT, hT0inv⟩ := Defeq.lam_inv hT0 hΓ
            obtain ⟨_, hπ⟩ := hT0inv.right
            obtain ⟨⟨u0, hD0⟩, -⟩ := hπ.forallE_inv
            obtain ⟨-, Drep, hRepD, hEqD⟩ :=
              hMD.2.1 L hLD en.d.val Γ ρ D₀ B₀ hΓ hrig hloc hb (.inr hrep0) ⟨u0, hD0⟩
            have hDD := hEqD u0 hD0
            obtain ⟨Dr', hdd, hdp, hde, -⟩ := hmD g val1 rfl W T Δ' L hX2 hT2 hO hLDom hps hu
              (hlev.lam_inv hcW).1 Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr0) Drep hRepD ⟨_, hDD.right⟩
            have hde' := hde _ hDD.right
            have hfr2 := QuoteFrame.snoc hfr0 hde'
            have hRBapp := (hmB g body rfl W T Δ' L hX4' hT4 hO hLB hps hu (hlev.lam_inv hcW).2 (Γ.snoc Drep)
              (ρ.extendRigid en.d.val) (Ξ.snocVar Dr') (liftFree φ) sub.lift (by rw [hiv]; exact hfr2)).1
              (Expr.lam D₀ B₀).wk (.var (Fin.last n)) (hlam.mp rfl) (repC_extendRigid Drep hb hrep0)
              (hrepB Drep hRepD) ⟨_, (Defeq.beta_wk_last hΓ hDD hbodyT).left⟩
            have hRBB := readsBack_trans hRBapp
              (fun T hT => (Defeq.beta_wk_last hΓ hDD (Defeq.snocConv hDD.symm hT)).symm)
            exact readsBack_lam hΓ hctx hsub hcL hDD hdd hdp hde' hRBB
        by_cases lam : bb = true
        · replace h := (evalWith_dite_pos lam).symm.trans h
          obtain ⟨node, constructed, h⟩ := bind_lift_ok h
          cases Result.ok_injective constructed
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Lam val1 body 0#u32 0#u8)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
          cases he
          refine hsem true { en4 with d := i1, depth := en4.depth } (engineWorld_congr rfl rfl rfl rfl) _ G4 _ hp5 (Found.lam hfd)
            ⟨fun _ => hbbv.mp lam, fun _ => rfl⟩ g
        · replace h := (evalWith_dite_neg lam).symm.trans h
          obtain ⟨node, constructed, h⟩ := bind_lift_ok h
          cases Result.ok_injective constructed
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Pi val1 body 0#u32 0#u8)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
          cases he
          refine hsem false { en4 with d := i1, depth := en4.depth } (engineWorld_congr rfl rfl rfl rfl) _ G4 _ hp5 (Found.pi hfd)
            ⟨fun h => (by cases h), fun hex => absurd (hbbv.mpr hex) lam⟩ g
      | Err _ =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨f, en5⟩, hfail, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp5 := ReadbackPostIn.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hfail)
        exact ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), fun _ _ he => by cases he⟩

private theorem workerQuoteSound_neutral {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteSoundMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) (flat : LevelMapBaseOK en.t)
    (hinv : Inv (worldIn (some .full) en) G Δ en) (ho : OuterOKIn (some .full) rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (h : (quoteMembers 1 (v, en)).evalWith calls (quoteMembers 1 (v, en)).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, observed⟩ := view_val_spec hvw hxv
  have hxv' := Option.some.inj (observed.symm.trans hsv)
  subst xv
  clear hxv
  obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with
    | neutral hh hargs => exact ⟨hh, hargs⟩
  obtain ⟨s, mid, hs, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨_, cut⟩ := member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ hs
  have midLegal := allReplies_suffix (cut ▸ legal)
  have hS : (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn (some .full) rows G Δ en E G1 ∧
        e1.val < termLen E.t.scope ∧ QuoteHeadMotive E G1 Δ en.d.val ch es e1) ∨
      (∃ G1 p, s = .inr p ∧ ReadbackPostIn (some .full) rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
        ∀ g e, p.1 = .Ok e → MotiveQuote g p.2 G1 Δ en.d.val (.neutral ch es) e) := by
    cases hd with
    | Var level ty =>
      dsimp only at hs
      by_cases far : level ≥ en.d
      · replace hs := (evalWith_dite_pos far).symm.trans hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨⟨f, en1⟩, hf, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        obtain ⟨_, _, rfl⟩ := fail_str_engine_eq hf
        exact .inr ⟨G, _, rfl, ReadbackPostIn.of_engine ho (EnginePost.of_failure hinv),
          (fun _ he => by cases he), fun _ _ he => by cases he⟩
      · replace hs := (evalWith_dite_neg far).symm.trans hs
        obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
        obtain ⟨i1, hi1, hs⟩ := bind_lift_ok hs
        obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
        have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
          legal nodeRun
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        have hlv : level.val < en.d.val := by
          have : ¬ (en.d.val ≤ level.val) := far
          omega
        have hiv : i.val = en.d.val - 1 := u32_sub_one_val hi (by omega)
        have hi1v : i1.val = en.d.val - 1 - level.val := by
          rw [← Result.ok_injective hi1]
          change (UScalar.wrapping_sub i level).val = _
          rw [Leap.Refinement.Models.uscalar_wrapping_sub_val i level (by omega), hiv]
        obtain ⟨hp, hlt', hfd⟩ := ReadbackPostIn.node hinv ho (n := .Bound i1)
          (r := .bound i1.val) rfl (fun _ hv => by cases hv) hn
        refine .inl ⟨G, _, _, _, rfl, hp, hlt', fun g W T Δ' L hX _ _ hL _ _ _ k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
        have hcW := hX.node _ _ (Found.bound hfd)
        cases hhr with
        | rigid _ =>
          cases hh with
          | rigid hx _ => exact readsBack_bound hfr (hL.nodesAgree _ _ hcW) hi1v hlv hx
    | Local id =>
      dsimp only at hs
      obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
      obtain ⟨li, hli, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
      have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
        legal nodeRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      have hiv : i.val = id.val := by
        simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val id
      have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      have hne := hinv.locals_ne_of_local hsv hsph hli' ha
      obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Free li.index)
        (r := .free li.index) rfl (fun _ _ => hne) hn
      refine .inl ⟨G, _, _, _, rfl, hp, hlt, fun g W T Δ' L hX _ _ hL _ _ _ k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
      have hcW := hX.node _ _ (Found.free hfd)
      cases hhr with
      | loc hi' _ =>
        have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi')
        subst hli2
        cases hh with
        | loc he _ _ => exact readsBack_free hfr (hL.nodesAgree _ _ hcW) he
    | Let val0 ty0 =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, applyRun, hs⟩ := bind_body_ok hs
      obtain ⟨xv, tv, rfl, hxv, _⟩ : ∃ xv tv, ch = .letVal xv tv ∧ ReadsVal (EngineRd en) val0 xv ∧ ReadsVal (EngineRd en) ty0 tv := by
        cases hhr with | letVal hv ht => exact ⟨_, _, rfl, hv, ht⟩
      have hbx : xv.Below en.d.val := by cases hbh with | letVal hx _ => exact hx
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      obtain ⟨hGv, husable, hheadCh⟩ := hinv.neuOrigin v (.Let val0 ty0) sp vs hsv hsph
      have hheadA : (headOrigin G (EngineRd en) (.Let val0 ty0)).Allows Δ := by
        rw [hGv] at ha; exact LocalOrigin.join_allows_left ha
      have hvalA : (G.handles.val val0).Allows Δ := hheadCh.1 Δ hheadA
      have hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ := fun u hu => husable u hu Δ ha
      have hj : ((G.handles.val val0).join (LocalOrigin.joinList (vs.map G.handles.val))).Allows Δ :=
        (LocalOrigin.joinList_allows_refines hvalA (fun o' ho' => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'; exact hvsA u hu)).1
      obtain ⟨G1, hp1e, hout⟩ := Knot.engine_apply_spine_soundP (engineWorld en) o q legal hinv
        hxv hspr hsph hbx hbel hvalA hvsA (bodyAt_of applyRun)
      obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have hp1 := ReadbackPostIn.of_engine ho hp1e
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
      | Ok applied =>
        obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
        obtain ⟨p, after2, hq, hs⟩ := bind_call_ok hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨G2, hp2, hout2, hm2⟩ := (ih 0 _ after p after2 hq).2 afterLegal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hvr
          (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) (Knot.point_self _ _)
        refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2,
          fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr eTerm hrep htyped => ?_⟩
        cases hrep with
        | @neutral _ _ h' args' hhr' hlen hargsR =>
          cases hhr' with
          | letVal hrepx _ _ =>
            obtain ⟨hX1, hT1⟩ := hp2.later hX hT
            obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
            have hMA : MotiveApplySpine W g Δ' xv es vr :=
              derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
            have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.applySpine xv es vr)) L :=
              hL.of_sub fun c hc => by
                rcases hc with hc | hc | ⟨a0, ha0, hca⟩
                · exact .inr hc
                · exact .inl (.neuHead (.letVal hc))
                · exact .inl (.neuSpine ha0 hca)
            have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
            have hargsF2 : List.Forall₂ (RepC W L Γ ρ) es args' :=
              List.forall₂_iff_get.mpr ⟨hlen, fun j hj1 hj2 => hargsR j hj1⟩
            obtain ⟨-, R, hRepR, hEqR⟩ := hMA.2 L hLA en.d.val Γ ρ h' args' hfrok hrig hloc hbx hbel hrepx hargsF2 htyped
            have hLV : WorldAgreesC W g (fun c => CValNames W.node vr c ∨ CCtxNames W.node Δ' c) L :=
              hL.mono fun c hc => by
                rcases hc with hc | hc
                · exact (hMA.1 c hc).of_sub fun c' hc' => by
                    rcases hc' with hc' | hc' | ⟨a0, ha0, hca⟩
                    · exact .inr hc'
                    · exact .inl (.neuHead (.letVal hc'))
                    · exact .inl (.neuSpine ha0 hca)
                · exact .ofKey (.inr hc)
            have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
              (htyped.imp fun T hT => (hEqR T hT).right)
            exact readsBack_trans hRB hEqR
    | Proj n i s1 =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
      obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
        cases hhr with
        | proj hrs => exact ⟨_, rfl, hrs⟩
      have hbs : r0.Below en.d.val := by
        cases hbh with
        | proj h0 => exact h0
      have has : (G.handles.val s1).Allows Δ := by
        obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
        obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
        rw [hGv] at ha
        exact LocalOrigin.join_allows_left ha
      obtain ⟨G1, hp1, hout1, hm1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrs hbs has (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 0 _ q (r1, en1) after hq).1
      have afterLegal := allReplies_suffix (cut ▸ legal)
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ _ he => by cases he⟩
      | Ok val =>
        obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
        have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store hp1.outer.levels.mem
          afterLegal nodeRun
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
        obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Proj n i val)
          ⟨rs, rfl, hrs'⟩ (fun _ hv => by cases hv) hn
        refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        have hcW := hX.node _ _ (Found.proj hfd)
        refine readsBack_proj hfr (hL.nodesAgree _ _ hcW) hh fun recv' hrr hrt => ?_
        exact hm1 g val rfl W T Δ' L hX1 hT1 hO (hL.of_sub fun c hc => by
            rcases hc with hc | hc
            · exact .inl (.neuHead (.projRecv hc))
            · exact .inr hc)
          hps hu (hlev.proj_inv hcW) Γ ρ Ξ φ sub hfr recv' hrr hrt
    | Stuck f =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
      obtain ⟨f0, rfl, hrf⟩ : ∃ f0, ch = .stuck f0 ∧ ReadsVal (EngineRd en) f f0 := by
        cases hhr with
        | stuck hrf => exact ⟨_, rfl, hrf⟩
      have hbf : f0.Below en.d.val := by
        cases hbh with
        | stuck h0 => exact h0
      have haf : (G.handles.val f).Allows Δ := by
        obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
        obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Stuck f) sp vs hsv hsph
        rw [hGv] at ha
        exact LocalOrigin.join_allows_left ha
      obtain ⟨G1, hp1, hout1, hm1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrf hbf haf (Knot.point_self _ _)
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ _ he => by cases he⟩
      | Ok val =>
        cases Result.ok_injective finish
        refine .inl ⟨G1, _, _, _, rfl, hp1, hout1 val rfl,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh ht => ?_⟩
        cases hh with
        | stuck hrep =>
          exact hm1 g val rfl W T Δ' L hX hT hO (hL.of_sub fun c hc => by
              rcases hc with hc | hc
              · exact .inl (.neuHead (.stuck hc))
              · exact .inr hc)
            hps hu hlev Γ ρ Ξ φ sub hfr h' hrep ht
    | Const n l c1 =>
      dsimp only at hs
      obtain ⟨vw1, hvw1, hs⟩ := bind_lift_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_lift_ok hs
      obtain ⟨levels, hlevs, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨exported, levels1⟩, after, loopRun, hs⟩ := bind_body_ok hs
      obtain ⟨t1, shape, hls, wf, flat₁, hl0⟩ := workerQuoteLevels_src hinv.levels.mem ho.levels.mem flat legal loopRun
      obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have eq : exported = {en with t := t1} := shape
      subst exported
      have hp1 : ReadbackPostIn (some .full) rows G Δ en { en with t := t1 } G :=
        ReadbackPostIn.of_levels hinv ho hls
      obtain ⟨⟨e1, t⟩, _, constRun, hs⟩ := bind_body_ok hs
      have hcst := Leap.Host.Transfer.term.Terms.constant_src hp1.outer.store.terms.store wf
        afterLegal constRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      obtain ⟨us, rfl, hus⟩ : ∃ us, ch = .const n us c1 ∧ (EngineRd en).LvlsReads l us := by
        cases hhr with
        | const hus => exact ⟨_, rfl, hus⟩
      have hsl := view_levels_spec hvw1 hus hs1
      have hlv : levels.val = s1.val := by
        have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s1 (fun _ _ => rfl)
        rw [hlevs, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm
      have hlen := hsl.length_eq
      have hev := quote_loop0_eval _ _ _ _ _ _ _ _ _ _ _ us _ _ _ _ hl0 ho.levels hinv.levels.mem
        (by rw [hlv, hlen]) (by simp [alloc.vec.Vec.len, hlv, hlen])
        (fun j hj hu => ⟨fun h0 => absurd h0 (by simp), fun _ => by
          have := List.forall₂_iff_get.mp hsl
          simp only [hlv]; exact this.2 j (by rw [← hlv]; exact hj) hu⟩)
      unfold term.Terms.constant at hcst
      obtain ⟨ua, hua, hcst⟩ := bind_eq_ok hcst
      obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Const n ua) rfl
        (fun _ hv => by cases hv) hcst
      refine .inl ⟨G, _, _, _, rfl, hp1.trans hp2, hlt,
        fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
      obtain ⟨hX2, -⟩ := hp2.later hX hT
      obtain ⟨old, hcold, hsame⟩ := hfd
      cases old with
      | Const n' ua' =>
        obtain ⟨rfl, hua'⟩ := hsame
        have hcW := hX.node _ _ hcold
        refine readsBack_const (hL.nodesAgree _ _ hcW) ?_ hh
        have hlist : UniverseArgs.toList ua' = levels1.val := by
          rw [hua', universe_args_toList hua]; simp [alloc.vec.Vec.deref]
        have hscope := hlev.const_inv hcW
        rw [hlist] at hscope ⊢
        refine (forall₂_and_left hev hscope).imp fun j u ⟨hj, hju⟩ => ⟨?_, ?_⟩
        · obtain ⟨rr, hrr⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup (hps ▸ hj)
          exact ⟨_, rr, hrr, rfl⟩
        · exact hL.levelsAgree j u (hX2.level j u (engineWorld_level.mpr hju))
      | _ => simp [NodeSame] at hsame
  rcases hS with ⟨G1, E, hd', e1, rfl, hp1, he1, hcl1⟩ | ⟨G1, p, rfl, hp1, hout1, hcl1⟩
  · simp only at h
    obtain ⟨i, hi, h⟩ := bind_lift_ok h
    obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨s2, after, hloop, h⟩ := bind_call_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    have hiv : i.val = sp.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val sp
    have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
    have hi1v : i1.val = s1.len.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val s1.len
    have hpre := spine_args_preIn hinv hsv hspr hbel ha hp1 hs1'
    have hrec := (ih 3 _ mid s2 after hloop).2 midLegal (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer
      he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
      (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) (Knot.point_self _ _)
    have hesl : es.length = s1.len.val := by
      cases hspr with
      | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
        have hns : s1 = node := Option.some.inj (hs1'.symm.trans (hp1.ext.spines _ _ hnd))
        subst hns
        rw [← hlen, hvlen]
    have hidx := spine_arg_index hspr hp1.toQuotePost hs1'
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt, hsp, hmL⟩ := hrec
      refine ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
      cases he
      intro W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr e hrep htyped
      cases hrep with
      | @neutral _ _ h' args' hhr' hlen hargsR =>
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨T0, hT0⟩ := htyped
        have hRBh := hcl1 g W T Δ' L hX1 hT1 hO hL hps hu (hlev.of_spine (hsp.mono hX)) Γ ρ Ξ φ sub hfr h'
          hhr' (applyArgs_head_typed hT0)
        have hd : E.d.val = en.d.val := by rw [hp1.d]
        refine hmL g W T Δ' L hX hT hO ?_ hps hu hlev Γ ρ Ξ φ sub (by rw [hd]; exact hfr) h' args'
          (by rw [← hlen, hesl, hi1v]; rfl) ?_ ⟨T0, hT0⟩ hRBh
        · refine hL.of_sub fun c hc => ?_
          rcases hc with hc | ⟨j, w, a, -, hj, hw, hra, hca⟩
          · exact .inr hc
          · exact .inl (.neuSpine (List.mem_of_getElem? (hidx j w a (by rw [← hi1v]; exact hj) hw hra)) hca)
        · intro j w a _ hj hw hra
          have hja := hidx j w a (by rw [← hi1v]; exact hj) hw hra
          have hjl : j < es.length := by rw [hesl, ← hi1v]; exact hj
          obtain ⟨hes, -⟩ := List.getElem?_eq_some_iff.mp hja
          refine ⟨args'[j]'(by rw [← hlen]; exact hjl), by simp [← hlen, hjl], ?_⟩
          have := hargsR j hjl
          rwa [show es[j]'hjl = a from (List.getElem?_eq_some_iff.mp hja).2] at this
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout, hne⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout, fun g e he => absurd he (hne e)⟩
  · obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hcl1⟩

/-- The stored byte vector is the one read back by the returned node, including on reuse. -/
private theorem workerQuoteSound_byteArray {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {a0 : alloc.sync.Arc (alloc.vec.Vec U8)}
    {i2 : U32} {t : term.Terms} {q mid : Cursor pureSignature} {v i : U32} {a : CVal}
    (hr : ReadsVal (EngineRd en) v a) (hsv : (EngineRd en).slotVal v = some (.ByteArray i))
    (hinv : Inv (worldIn (some .full) en) G Δ en) (ho : OuterOKIn (some .full) rows en)
    (slot : en.s.byte_arrays.val[i.val]? = some a0)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (nodeRun : (Twin.Body.Kernel.term.Terms.node en.t (.ByteArray a0)).eval
      (Twin.Body.Kernel.term.Terms.node en.t (.ByteArray a0)).entry q = .ok ((i2, t), mid)) :
    ReadbackPostIn (some .full) rows G Δ en { en with t := t } G ∧ i2.val < termLen t.scope ∧
      ∀ g, MotiveQuote g { en with t := t } G Δ en.d.val a i2 := by
  have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem legal nodeRun
  obtain ⟨m, rfl, b, hb', hbv⟩ : ∃ m, a = .byteArray m ∧
      ∃ b, en.s.byte_arrays.val[i.val]? = some b ∧ b.val.map (fun x => UInt8.ofNat x.val) = m := by
    cases hr with
    | byteArray hv hna => rw [hsv] at hv; cases hv; exact ⟨_, rfl, hna⟩
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  cases Option.some.inj (slot.symm.trans hb')
  obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .ByteArray a0) rfl
    (fun _ hv => by cases hv) hn
  refine ⟨hp, hlt, fun g => ?_⟩
  obtain ⟨old, hco, hso⟩ := hfd
  cases old with
  | ByteArray b2 =>
    have hb2 : b2 = a0 := hso
    rw [← hbv, ← hb2]
    exact motiveQuote_byteArray hco
  | _ => simp [NodeSame] at hso

-- Mirrors `QuoteSound.quote_sound_call_step` over the Twin `MBody` value dispatch.
private theorem workerQuoteSound_member1 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 1) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 1 x) (quoteMembers 1 x) := by
  intro calls ih q out rest h
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ h, ?_⟩
  intro legal flat G Δ en en' v a r hinv ho hr hb ha matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  have memberRun := h
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv
  cases xv
  case Neutral hd sp =>
    exact workerQuoteSound_neutral ih legal flat hinv ho hr hb ha hsv memberRun
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, after, exportRun, h⟩ := bind_body_ok h
    obtain ⟨t1, shape, hls, wf, flat₁, hex⟩ := workerExportLevel_src hinv.levels.mem ho.levels.mem flat legal exportRun
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have afterLegal := allReplies_suffix (cut ▸ legal)
    have eq : en1 = {en with t := t1} := shape
    subst en1
    have hp1 : ReadbackPostIn (some .full) rows G Δ en { en with t := t1 } G :=
      ReadbackPostIn.of_levels hinv ho hls
    obtain ⟨⟨i, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store wf
      afterLegal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨u, rfl, hlu⟩ : ∃ u, a = .sort u ∧ (EngineRd en).LvlReads l u := by
      cases hr with
      | sort hv hl => cases Option.some.inj (hsv.symm.trans hv); exact ⟨_, rfl, hl⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | nat hv _ | str hv | byteArray hv _ | unused hv =>
        cases Option.some.inj (hsv.symm.trans hv)
    obtain ⟨-, -, -, hev⟩ := export_level_eval _ _ _ hex u ho.levels hinv.levels.mem hlu
    obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .«Sort» l1) rfl
      (fun _ hv => by cases hv) hn
    refine ⟨G, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
    cases he
    exact motiveQuote_sort (Found.sort hfd) (LvlEval.mono hp2.xL hev)
  case Nat i =>
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨a0, ha0, h⟩ := bind_lift_ok h
    obtain ⟨a1, ha1, h⟩ := bind_lift_ok h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
      legal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨m, rfl, b, hb', hbv⟩ : ∃ m, a = .nat m ∧ ∃ b, en.s.nats.val[i.val]? = some b ∧ b.val = m := by
      cases hr with
      | nat hv hna => cases Option.some.inj (hsv.symm.trans hv); exact ⟨_, rfl, hna⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | str hv | byteArray hv _ | unused hv =>
        cases Option.some.inj (hsv.symm.trans hv)
    have hi1v : i1.val = i.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val i
    have ha0' := vec_index ha0
    rw [hi1v, hb'] at ha0'
    cases ha0'
    simp only [lift, alloc.sync.Arc.clone] at ha1
    cases Result.ok_injective ha1
    obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Nat a0) rfl
      (fun _ hv => by cases hv) hn
    refine ⟨G, hp, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
    cases he
    obtain ⟨old, hco, hso⟩ := hfd
    cases old with
    | Nat b2 =>
      have hb2 : b2.val = a0.val := hso
      rw [← hbv, ← hb2]
      exact motiveQuote_nat hco
    | _ => exact False.elim hso
  case Str e =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    obtain rfl : a = .str e := by
      cases hr with
      | str hv => cases Option.some.inj (hsv.symm.trans hv); rfl
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | byteArray hv _ | unused hv =>
        cases Option.some.inj (hsv.symm.trans hv)
    refine ⟨G, ReadbackPostIn.refl hinv ho, fun e' he => ?_, fun g e' he => ?_⟩
    · cases he
      exact termCell_some_lt ho.store.terms.store.packed hs
    · cases he
      exact motiveQuote_str
  case ByteArray i =>
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨a0, ha0, h⟩ := bind_lift_ok h
    obtain ⟨a1, ha1, h⟩ := bind_lift_ok h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hi1v : i1.val = i.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val i
    have ha0' := vec_index ha0
    rw [hi1v] at ha0'
    simp only [lift, alloc.sync.Arc.clone] at ha1
    cases Result.ok_injective ha1
    obtain ⟨post, bound, quote⟩ := workerQuoteSound_byteArray hr hsv hinv ho ha0' legal nodeRun
    exact ⟨G, post, fun _ he => by cases he; exact bound, fun g _ he => by cases he; exact quote g⟩
  case Unused =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, en1⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, rfl⟩ := fail_str_engine_eq hfail
    exact ⟨G, ReadbackPostIn.of_engine ho (EnginePost.of_failure hinv),
      (fun _ he => by cases he), fun _ _ he => by cases he⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    dsimp only at h
    refine workerQuoteSound_binder ih legal flat hinv ho hr hb ha hsv hshape h ?_
    dsimp only [VerifierHoldsImpl.quoteBinderBody]
    rfl

/-- Legal Twin execution of `nbe.Engine.quote` establishes `ReadbackPostIn`, term bound,
and `MotiveQuote` on `.Ok`. -/
theorem workerQuote_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn (some .full) rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  have post := Body.mutual_spec (spec := quoteSoundMemberSpec o rows) quoteMembers
    (fun
      | ⟨0, _⟩, x => workerQuoteSound_member0 x
      | ⟨1, _⟩, x => workerQuoteSound_member1 x
      | ⟨2, _⟩, x => workerQuoteSound_member2 x
      | ⟨3, _⟩, x => workerQuoteSound_member3 x
      | ⟨n + 4, h⟩, _ => absurd h (by omega))
    0 (en, v) q (r, en') rest run
  exact post.2 legal flat inv (outer.toIn (some .full)) hr hb ha (Knot.point_self _ _)

/-! ### 3. Twin `eval_term`, `types_agree`, `reduce`, `infer`, `defeq` soundness -/

/-- Accepting Twin run of `nbe.Engine.eval_term` produces a valid root-environment evaluation
with `Replays`. -/
theorem eval_term_okP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((.Ok v, en'), rest)) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧ ReadsVal (EngineRd en') v a ∧ (∀ k, a.Below k) ∧
      (G'.handles.val v).Allows Δ ∧ Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at h
  obtain ⟨⟨r0, en1⟩, after, hev, h⟩ := body_bind_ok h
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, hp1, hout⟩ := Knot.engine_eval_soundP W o q legal hinv hroot CEnv.Below.root hrootA (bodyAt_of hev)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at h
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP h
  obtain ⟨a, har, hsc, hus, hevd⟩ := hout
  have heA : (evalOrigin W Δ G1.handles nbe.ROOT e).Allows Δ :=
    evalOrigin_allows_of_env (by rw [hp1.ghost.envOrigin hroot]; exact hrootA)
  exact ⟨G1, a, hp1, har, fun k => hsc k CEnv.Below.root, hus Δ heA, Evidence.replays hevd heA⟩

/-- Accepting (`true`) Twin run of `nbe.Engine.types_agree` establishes `ConvReplays`. -/
theorem types_agree_trueP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ en) (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (hbx : ax.Below en.d.val) (hby : ay.Below en.d.val)
    (hax : (G.handles.val x).Allows Δ) (hay : (G.handles.val y).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((.Ok true, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvReplays W G'.locals Δ ax ay := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at h
  obtain ⟨⟨r0, en1⟩, after, hcv, h⟩ := body_bind_ok h
  obtain ⟨G1, hp1, hout⟩ := Knot.engine_conv_entry_soundP W o q legal hinv hx hy hbx hby hax hay (bodyAt_of hcv)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at h
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP h
  exact ⟨G1, hp1, ConversionEvidence.replays (hout rfl) (LocalOrigin.join_allows hax hay)⟩

/-- Accepting Twin run of `check.Checker.reduce` establishes `QuotePost`, term bound, and `ReduceMotive`. -/
theorem reduce_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK ck.en.t) (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = .ok ((.Ok w, ck'), rest)) :
    ∃ G', QuotePost .full rows G Δ ck.en ck'.en G' ∧ ck'.en.locals = ck.en.locals ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧ ∀ g, ReduceMotive g ck'.en G' Δ ck.en.d.val e w := by
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at h
  obtain ⟨b, mid0, iwRun, h⟩ := body_bind_ok h
  obtain ⟨_, cut0⟩ := body_prefix _ _ iwRun
  have legal0 := allReplies_suffix (cut0 ▸ legal)
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    obtain ⟨fin, _⟩ := body_lift_ok h
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    cases hr
    refine ⟨G, QuotePost.refl (scope := .full) hinv ho, rfl, rfl, he,
      fun g W T Δ' L _ _ _ _ _ _ _ k n Γ ρ Ξ φ sub hfr _ _ e' hd hp _ => ?_⟩
    obtain ⟨hΓ, hctx, hsub, -⟩ := hfr
    exact readsBack_of_eq hΓ hctx hsub hd hp (fun _ h => h)
  · replace h := (body_dite_neg hb).symm.trans h
    obtain ⟨⟨r0, en1⟩, mid1, hev, h⟩ := body_bind_ok h
    obtain ⟨_, cut1⟩ := body_prefix _ _ hev
    have legal1 := allReplies_suffix (cut1 ▸ legal0)
    cases r0 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok h
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok val =>
      obtain ⟨G1, a, hp1, hr1, hb1, ha1, hre⟩ := eval_term_okP (engineWorld ck.en) hinv legal0 hev
      have hq1 := ReadbackPostIn.of_engine (ho.toIn (some .full)) hp1
      obtain ⟨⟨r1, en2⟩, mid2, hwh, h⟩ := body_bind_ok h
      obtain ⟨_, cut2⟩ := body_prefix _ _ hwh
      have legal2 := allReplies_suffix (cut2 ▸ legal1)
      cases r1 with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok h
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      | Ok val1 =>
        rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at hwh
        obtain ⟨⟨r2, en2'⟩, after2, hw2, hv2⟩ := body_bind_ok hwh
        obtain ⟨G2, hp2, hout2⟩ := Knot.engine_whnf_soundP (engineWorld en1) o mid1 legal1
          hq1.inv hr1 (hb1 _) ha1 (bodyAt_of hw2)
        rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at hv2
        obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv2
        have hq2 := ReadbackPostIn.of_engine hq1.outer hp2
        obtain ⟨⟨r3, en3⟩, mid3, hrb, h⟩ := body_bind_ok h
        obtain ⟨fin, _⟩ := body_lift_ok h
        obtain ⟨hr3, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at hrb
        obtain ⟨⟨r4, en4⟩, after3, hq, hv3⟩ := body_bind_ok hrb
        rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at hv3
        cases hr3
        obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv3
        obtain ⟨bv, hbr, hbsc, hbus, hwev⟩ := hout2
        have hq12 := hq1.trans hq2
        obtain ⟨G3, hq3, hout3, hm3⟩ := workerQuote_soundP
          (flat.of_mapKeep (hq12.map arcGetMutLaw)) hq2.inv hq2.outer.toOuter hbr
          (by rw [hp2.sameD]; exact hbsc _ (hb1 _)) (hbus Δ ha1) legal2 hq
        refine ⟨G3, (hq12.trans hq3).toQuotePost, hq3.sameLocals.trans (hp2.sameLocalsVec.trans hp1.sameLocalsVec),
          rfl, hout3 _ rfl,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr hEnv hav e' hd hp hty => ?_⟩
        obtain ⟨hX2, hT2⟩ := hq3.later hX hT
        obtain ⟨hX1, hT1⟩ := hq2.later hX2 hT2
        obtain ⟨hX0, -⟩ := hq1.later hX1 hT1
        have hfr0 := hfr
        obtain ⟨hΓ, hctx, hsub, hfa, hloc, hrig, -⟩ := hfr
        have hME : MotiveEval W g Δ' CEnv.empty e a :=
          derives_sound hL.knownMatch ((hre.mono hX0 hT1) Δ' hO)
        have hLE : WorldAgreesC W g (Form.inputNames W Δ' (.eval CEnv.empty e a)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr hc
            · exact (CEnvNames.empty_cells hc).elim
            · exact .inl hc
        obtain ⟨T0, hT0⟩ := hty
        obtain ⟨-, A, hRepA, hEqA⟩ := hME.2 L hLE ck.en.d.val Γ ρ L.ps L.hnodup k Ξ φ Level.param sub e'
          hΓ hrig hloc (CEnv.Below.mk (fun _ h => by cases h)) hfa.1 (cenvRepOn_empty_of_avoids hEnv hav) hd hp
          ⟨T0, by simpa using hT0⟩
        have hEqA' : ∀ T', L.E[Γ] ⊢ e'.subst sub : T' → L.E[Γ] ⊢ e'.subst sub ≡ A : T' :=
          fun T' h => by simpa using hEqA T' (by simpa using h)
        have hMW : MotiveWhnf W g Δ' a bv := derives_sound hL.knownMatch (Evidence.derives_at hwev hX1 hT2 hO ha1)
        have hfootA : ∀ c, CValNames W.node a c →
            CFootprint W g (fun c => CTermNames W.node e c ∨ CCtxNames W.node Δ' c) c :=
          fun c hc => (hME.1 c hc).of_sub fun c' hc' => by
            rcases hc' with hc' | hc' | hc'
            · exact .inr hc'
            · exact (CEnvNames.empty_cells hc').elim
            · exact .inl hc'
        have hLW : WorldAgreesC W g (Form.inputNames W Δ' (.whnf a bv)) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact .ofKey (.inr hc)
            · exact hfootA c hc
        obtain ⟨-, B, hRepB, hEqB⟩ := hMW.2 L hLW ck.en.d.val Γ ρ A hΓ hrig hloc (hb1 _) hRepA
          ⟨_, (hEqA' _ hT0).right⟩
        have hLq : WorldAgreesC W g (fun c => CValNames W.node bv c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMW.1 c hc).mono fun c' hc' => by
                rcases hc' with hc' | hc'
                · exact .ofKey (.inr hc')
                · exact hfootA c' hc'
            · exact .ofKey (.inr hc)
        have hRB := hm3 g w rfl W T Δ' L hX hT hO hLq hps hu hlev Γ ρ Ξ φ sub
          (by rw [hp2.sameD, hp1.sameD]; exact hfr0) B hRepB ⟨_, (hEqB _ (hEqA' _ hT0).right).right⟩
        exact readsBack_trans hRB fun T' h => (hEqA' T' h).trans (hEqB T' (hEqA' T' h).right)

/-- A successful infer-and-quote pair at the end of a written binder spine.
The concrete environment may contain both fresh variables and definitions.
Inference replays in the extended local table, and the quoted result reads
back as the same type at the original binder depth. -/
theorem written_leaf_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en mid out : nbe.Engine} {e w : U32} {v : nbe.V}
    {env : nbe.EnvId} {σ : CEnv} {q rest q' rest' : Cursor pureSignature}
    (flat : LevelMapBaseOK en.t) (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hinf : (Twin.Body.Kernel.nbe.Engine.infer en true env e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en true env e).entry q = .ok ((.Ok v, mid), rest))
    (legal' : AllReplies (LegalReply pureSessionProgram.closures o) q')
    (hq : (Twin.Body.Kernel.nbe.Engine.quote mid v).eval
      (Twin.Body.Kernel.nbe.Engine.quote mid v).entry q' = .ok ((.Ok w, out), rest')) :
    ∃ G' τ, ReadbackPostIn (some .full) rows G Δ en out G' ∧ w.val < termLen out.t.scope ∧
      Replays (engineWorld en) G'.locals Δ (.infer .full σ e τ) ∧
      ∀ g, MotiveQuote g out G' Δ en.d.val τ w := by
  obtain ⟨G1, hp1, hinfOut⟩ := Knot.engine_infer_soundP (engineWorld en) o q legal
    hinv read below allows (bodyAt_of hinf)
  obtain ⟨τ, hvR, hvSc, hvUs, hvEv⟩ := hinfOut
  have heA : (evalOrigin (engineWorld en) Δ G.handles env e).Allows Δ := evalOrigin_allows_of_env allows
  have hR : Replays (engineWorld en) G1.locals Δ (.infer .full σ e τ) :=
    Replays.of_frames (fun Δ' hf => ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv (.refl _)
      (fun _ _ _ h => h) Δ' hf) heA
  have hq1 := ReadbackPostIn.of_engine (ho.toIn (some .full)) hp1
  obtain ⟨G3, hq3, hout3, hm3⟩ := workerQuote_soundP
    (flat.of_mapKeep (hq1.map arcGetMutLaw)) hq1.inv hq1.outer.toOuter hvR
    (by rw [hp1.sameD]; exact hvSc _ below) (hvUs Δ heA) legal' hq
  exact ⟨G3, τ, hq1.trans hq3, hout3 _ rfl, hR.mono (.refl _) hq3.ghost.locals,
    fun g => by rw [← hp1.sameD]; exact hm3 g w rfl⟩

/-- Successful written inference either invokes a binder callback after
the heartbeat and depth check, or quotes an ordinary inference result.
Each call starts with the replies left by the preceding call. -/
theorem infer_written_casesP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {e w : U32}
    {env : nbe.EnvId} {q rest : Cursor pureSignature}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.infer_written en env e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_written en env e).entry q = .ok ((.Ok w, out), rest)) :
    ∃ start, (∃ pre, q = pre ++ start) ∧ AllReplies (LegalReply pureSessionProgram.closures o) start ∧
    ((∃ mid v next,
      (Twin.Body.Kernel.nbe.Engine.infer en true env e).eval
        (Twin.Body.Kernel.nbe.Engine.infer en true env e).entry start = .ok ((.Ok v, mid), next) ∧
      (Twin.Body.Kernel.nbe.Engine.quote mid v).eval
        (Twin.Body.Kernel.nbe.Engine.quote mid v).entry next = .ok ((.Ok w, out), rest)) ∨
    (∃ mid next last,
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
        (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry start = .ok ((.Ok (), mid), next) ∧
      ¬ mid.depth.wrapping_add 1#u32 > mid.depth_limit ∧
      out = { last with depth := last.depth.wrapping_sub 1#u32 } ∧
      let inside := { mid with depth := mid.depth.wrapping_add 1#u32 }
      (∃ ty b nm info, (engineWorld en).node e = some (.Lam ty b nm info) ∧
        let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once
          (env, ty, b, nm, info, e) inside
        body.eval body.entry next = .ok ((.Ok w, last), rest)) ∨
      (∃ ty v b nm nd, (engineWorld en).node e = some (.Let ty v b nm nd) ∧
        let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once
          (env, e, ty, v, nd, b, nm) inside
        body.eval body.entry next = .ok ((.Ok w, last), rest)))) := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_written.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  change (Twin.Body.Kernel.nbe.Engine.infer_written.member (en, env, e)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.infer_written.member (en, env, e)).entry q = .ok ((.Ok w, out), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.infer_written.member at run
  obtain ⟨vw, view, run⟩ := bind_lift_ok run
  obtain ⟨nv, _, decoded, run⟩ := bind_body_ok run
  have tv : vw.t = en.t := by
    unfold nbe.Engine.view at view
    cases Result.ok_injective view
    rfl
  have got := Transfer.nbe.View.view_node_src (by rw [tv]; exact ho.store.terms.store.packed)
    (by rw [tv]; exact ho.store.terms.store.extra) legal decoded
  obtain ⟨node, cell, _, _, lam, _, letE, _⟩ := view_node_world hinv.world view got
  obtain ⟨_, cut⟩ := body_prefix _ _ decoded
  have legal1 := allReplies_suffix (cut ▸ legal)
  refine ⟨_, ⟨_, cut⟩, legal1, ?_⟩
  cases nv with
  | Lam ty b nm info | Let ty _ b nm info =>
    obtain ⟨⟨r, mid⟩, next, beat, run⟩ := bind_body_ok run
    cases r with
    | Err _ =>
      obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok u =>
      cases u
      obtain ⟨depth, hd, run⟩ := bind_lift_ok run
      cases Result.ok_injective hd
      by_cases over : mid.depth.wrapping_add 1#u32 > mid.depth_limit
      · replace run := (evalWith_dite_pos over).symm.trans run
        obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      · replace run := (evalWith_dite_neg over).symm.trans run
        obtain ⟨⟨res, last⟩, _, cb, run⟩ := bind_call_ok run
        obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, step, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        refine .inr ⟨mid, next, last, beat, over, rfl, ?_⟩
        first
        | rw [lam _ _ _ _ rfl] at cell
          exact .inl ⟨_, _, _, _, cell, localRun _ _ _ _ _ cb⟩
        | rw [letE _ _ _ _ _ rfl] at cell
          exact .inr ⟨_, _, _, _, _, cell, localRun _ _ _ _ _ cb⟩
  | _ =>
    obtain ⟨⟨ri, mid⟩, _, hinf, run⟩ := bind_body_ok run
    cases ri with
    | Err _ =>
      obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok val => exact .inl ⟨mid, val, _, hinf, MBody.evalWith_ofBody_ok run⟩

abbrev writtenRunP {α : Type} (body : Body pureSignature α)
    (q : Cursor pureSignature) (result : α) (rest : Cursor pureSignature) :=
  body.eval body.entry q = .ok (result, rest)

private theorem written_lambda_extendP {env : nbe.EnvId} {b : U32}
    {en out : nbe.Engine} {x : nbe.V} {q rest : Cursor pureSignature}
    {res : core.result.Result U32 nbe.Fail}
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once
        (env, b) (en, x)) q (res, out) rest) :
    ∃ inner next, en.extend env x = .ok (inner, next) ∧
      writtenRunP (Twin.Body.Kernel.nbe.Engine.infer_written next inner b) q (res, out) rest := by
  unfold writtenRunP at h
  erw [Twin.Body.Kernel.nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member
    ((env, b), en, x)
  change MBody.evalWith calls body body.entry q = .ok ((res, out), rest) at run
  dsimp only [body, Twin.Body.Kernel.nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member] at run
  obtain ⟨⟨inner, next⟩, ext, call⟩ := bind_lift_ok run
  exact ⟨inner, next, ext, localRun _ _ _ _ _ (MBody.evalWith_call_ok call)⟩

/-- The lambda callback checks the written domain, checks the body under
a fresh value, and stores the resulting Pi with the same name and info. -/
theorem infer_written_lambdaP {env : nbe.EnvId} {e ty b nm w : U32} {info : U8}
    {en out : nbe.Engine} {q rest : Cursor pureSignature}
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once
        (env, ty, b, nm, info, e) en) q (.Ok w, out) rest) :
    ∃ u a q1 level c q2 dom d q3 x f inner next bt last q4 t,
      writtenRunP (Twin.Body.Kernel.nbe.Engine.infer en true env ty) q (.Ok u, a) q1 ∧
      writtenRunP (Twin.Body.Kernel.nbe.Engine.source_sort_level a u env ty) q1 (.Ok level, c) q2 ∧
      writtenRunP (Twin.Body.Kernel.nbe.Engine.eval c env ty) q2 (.Ok dom, d) q3 ∧
      d.fresh d.d dom = .ok (x, f) ∧
      nbe.Engine.extend { f with d := f.d.wrapping_add 1#u32 } env x = .ok (inner, next) ∧
      writtenRunP (Twin.Body.Kernel.nbe.Engine.infer_written next inner b) q3 (.Ok bt, last) q4 ∧
      writtenRunP (Twin.Body.Kernel.term.Terms.node last.t (.Pi ty bt nm info)) q4 (w, t) rest ∧
      out = { last with d := last.d.wrapping_sub 1#u32, t } := by
  unfold writtenRunP at h
  erw [Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.member
    ((env, ty, b, nm, info, e), en)
  change MBody.evalWith calls body body.entry q = .ok ((.Ok w, out), rest) at run
  unfold body Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.member at run
  obtain ⟨⟨r, a⟩, q1, inf, run⟩ := bind_body_ok run
  cases r
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨r, c⟩, q2, sort, run⟩ := bind_body_ok run
  cases r
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨r, d⟩, q3, ev, run⟩ := bind_body_ok run
  cases r
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨r, after⟩, q4, under, run⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨x, f⟩, fresh, under⟩ := bind_lift_ok under
  obtain ⟨_, depth, under⟩ := bind_lift_ok under
  cases Result.ok_injective depth
  obtain ⟨⟨r, last⟩, _, call, under⟩ := bind_call_ok under
  obtain ⟨pop, rfl⟩ := MBody.evalWith_lift_ok under
  obtain ⟨_, depth, pop⟩ := bind_eq_ok pop
  cases Result.ok_injective depth
  obtain ⟨_, test, pop⟩ := bind_eq_ok pop
  cases r
  case Err =>
    cases Result.ok_injective test
    obtain ⟨_, _, pop⟩ := bind_eq_ok pop
    cases (Prod.mk.inj (Result.ok_injective pop)).1
  cases Result.ok_injective test
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective pop)
  cases eq
  obtain ⟨⟨i, t⟩, _, node, run⟩ := bind_body_ok run
  obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases eq
  obtain ⟨inner, next, ext, recCall⟩ := written_lambda_extendP (env := env) (b := b)
    (en := { f with d := f.d.wrapping_add 1#u32 }) (x := x) (localRun _ _ _ _ _ call)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inf, sort, ev, fresh, ext, recCall, node, rfl⟩

/-- For a saturated mask the generated worker obtains the exact variable
set before reading its first element. The empty set never gets indexed. -/
noncomputable def writtenExactUse (en : nbe.Engine) (bt : U32) : Result (nbe.Engine × Bool) := do
  let o ← std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 en.s.exact_vars bt
  let vars ← core.option.Option.expect o (toStr "exact variable set")
  let empty ← alloc.vec.Vec.is_empty alloc.alloc.Global vars
  let used ← if empty then Result.ok false else do
    let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) vars 0#usize
    Result.ok (decide (i = 0#u32))
  Result.ok (en, used)


/-- A have binds a fresh value. An ordinary let evaluates its value and
installs the resulting let head. Both paths extend the environment before
the recursive call and restore binder depth before inspecting the result. -/
theorem infer_written_letP {env : nbe.EnvId} {e ty v b nm w : U32} {nd : Bool}
    {en out : nbe.Engine} {q rest : Cursor pureSignature}
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once
        (env, e, ty, v, nd, b, nm) en) q (.Ok w, out) rest) :
    ∃ tv a q1 x f q2 inner next bt last q3 view mask q4 m q5 used t,
      writtenRunP (Twin.Body.Kernel.nbe.Engine.check_let_value en env e ty v) q (.Ok tv, a) q1 ∧
      (if nd then a.fresh a.d tv = .ok (x, f) ∧ q2 = q1
       else ∃ value mid qi,
        writtenRunP (Twin.Body.Kernel.nbe.Engine.eval a env v) q1 (.Ok value, mid) qi ∧
        writtenRunP (Twin.Body.Kernel.nbe.Engine.head_value mid (.Let value tv)) qi (x, f) q2) ∧
      f.extend env x = .ok (inner, next) ∧
      writtenRunP (Twin.Body.Kernel.nbe.Engine.infer_written { next with d := next.d.wrapping_add 1#u32 } inner b)
        q2 (.Ok bt, last) q3 ∧
      (let popped := { last with d := last.d.wrapping_sub 1#u32 }
       popped.view = .ok view ∧ writtenRunP (Twin.Body.Kernel.nbe.View.mask view bt) q3 mask q4 ∧
       (if mask = scope_backend.ALL_VARIABLES then
          writtenRunP (Twin.Body.Kernel.nbe.Engine.exact_vars popped bt false) q4 m q5 ∧ writtenExactUse m bt = .ok (m, used)
        else m = popped ∧ q5 = q4 ∧ used = (mask &&& 1#u64 != 0#u64))) ∧
      (if used then writtenRunP (Twin.Body.Kernel.term.Terms.node m.t (.Let ty v bt nm nd)) q5 (w, t) rest
       else writtenRunP (Twin.Body.Kernel.term.Terms.subst m.t bt v) q5 (w, t) rest) ∧
      out = { m with t } := by
  unfold writtenRunP at h
  erw [Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.member
    ((env, e, ty, v, nd, b, nm), en)
  change MBody.evalWith calls body body.entry q = .ok ((.Ok w, out), rest) at run
  unfold body Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.member at run
  obtain ⟨⟨r, a⟩, q1, checked, run⟩ := bind_body_ok run
  cases r
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i tv
  obtain ⟨s, q2, branch, run⟩ := MBody.evalWith_bind_ok run
  have shape : match s with
    | .inl (f, _, x) =>
      if nd then a.fresh a.d tv = .ok (x, f) ∧ q2 = q1
      else ∃ value mid qi,
        writtenRunP (Twin.Body.Kernel.nbe.Engine.eval a env v) q1 (.Ok value, mid) qi ∧
        writtenRunP (Twin.Body.Kernel.nbe.Engine.head_value mid (.Let value tv)) qi (x, f) q2
    | .inr p => ∃ err, p.1 = .Err err := by
    by_cases hn : nd = true
    · replace branch := (evalWith_dite_pos hn).symm.trans branch
      obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok branch
      obtain ⟨⟨_, _⟩, fresh, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      simp only [hn, ite_true]
      exact ⟨fresh, trivial⟩
    · replace branch := (evalWith_dite_neg hn).symm.trans branch
      obtain ⟨⟨r, mid⟩, qi, ev, branch⟩ := bind_body_ok branch
      cases r with
      | Err _ =>
        obtain ⟨step, _⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective step
        exact ⟨_, rfl⟩
      | Ok value =>
        obtain ⟨⟨_, _⟩, _, head, branch⟩ := bind_body_ok branch
        obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective step
        simp only [hn]
        exact ⟨value, mid, qi, ev, head⟩
  rcases s with ⟨f, _, x⟩ | ⟨r, _⟩
  case inr =>
    obtain ⟨err, eq⟩ := shape
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1.symm.trans eq
  obtain ⟨⟨inner, next⟩, ext, run⟩ := bind_lift_ok run
  obtain ⟨_, push, run⟩ := bind_lift_ok run
  cases Result.ok_injective push
  obtain ⟨⟨res, last⟩, q3, call, run⟩ := bind_call_ok run
  obtain ⟨_, pop, run⟩ := bind_lift_ok run
  cases Result.ok_injective pop
  cases res
  case Err =>
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    iterate 2 obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bt _
  obtain ⟨view, read, run⟩ := bind_lift_ok run
  obtain ⟨mask, q4, maskRun, run⟩ := bind_body_ok run
  obtain ⟨⟨m, used⟩, q5, select, run⟩ := MBody.evalWith_bind_ok run
  let popped := { last with d := last.d.wrapping_sub 1#u32 }
  have vars : if mask = scope_backend.ALL_VARIABLES then
        writtenRunP (Twin.Body.Kernel.nbe.Engine.exact_vars popped bt false) q4 m q5 ∧ writtenExactUse m bt = .ok (m, used)
      else m = popped ∧ q5 = q4 ∧ used = (mask &&& 1#u64 != 0#u64) := by
    split
    next hm =>
      replace select := (evalWith_dite_pos hm).symm.trans select
      obtain ⟨_, _, exactVars, select⟩ := bind_body_ok select
      obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok select
      have exactRead := step
      iterate 4 obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      exact ⟨exactVars, exactRead⟩
    next hm =>
      replace select := (evalWith_dite_neg hm).symm.trans select
      obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok select
      obtain ⟨_, bits, step⟩ := bind_eq_ok step
      cases Result.ok_injective bits
      cases Result.ok_injective step
      exact ⟨rfl, rfl, rfl⟩
  by_cases hu : used = true
  · replace run := (evalWith_dite_pos hu).symm.trans run
    obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
    obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    cases eq
    exact ⟨tv, a, q1, x, f, q2, inner, next, _, last, q3, view, mask, q4, m, q5, used, _, checked, shape, ext,
      localRun _ _ _ _ _ call, ⟨read, maskRun, vars⟩, by rw [ite_eq_left hu]; exact node, rfl⟩
  · replace run := (evalWith_dite_neg hu).symm.trans run
    obtain ⟨⟨_, _⟩, _, sub, run⟩ := bind_body_ok run
    obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    cases eq
    exact ⟨tv, a, q1, x, f, q2, inner, next, _, last, q3, view, mask, q4, m, q5, used, _, checked, shape, ext,
      localRun _ _ _ _ _ call, ⟨read, maskRun, vars⟩, by rw [ite_eq_right hu]; exact sub, rfl⟩

/-- A successful let-value check justifies both the type and the value,
including conversion of the inferred type of the value. The same check
precedes the split between ordinary lets and haves. -/
theorem written_value_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {e ty v b nm : U32} {nd : Bool}
    {tv : nbe.V} {env : nbe.EnvId} {σ : CEnv} {q rest : Cursor pureSignature}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (cell : (engineWorld en).node e = some (.Let ty v b nm nd))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : writtenRunP (Twin.Body.Kernel.nbe.Engine.check_let_value en env e ty v) q (.Ok tv, out) rest) :
    ∃ G' D T u V, ReadbackPostIn (some .full) rows G Δ en out G' ∧
      ReadsVal (EngineRd out) tv D ∧ D.Below out.d.val ∧ (G'.handles.val tv).Allows Δ ∧
      Replays (engineWorld en) G'.locals Δ (.infer .full σ ty T) ∧
      Replays (engineWorld en) G'.locals Δ (.whnf T (.sort u)) ∧
      Replays (engineWorld en) G'.locals Δ (.infer .full σ v V) ∧
      Replays (engineWorld en) G'.locals Δ (.eval σ ty D) ∧
      ConvReplays (engineWorld en) G'.locals Δ D V := by
  have check : CheckLetValueSpec (engineWorld en) (fun a i x y z =>
      bodyAt (Twin.Body.Kernel.nbe.Engine.check_let_value a i x y z) q) :=
    Knot.of_post.Engine_check_let_value (fun x w mid run =>
      (Knot.evaluator_twin_spec (engineWorld en) o Twin.Body.Kernel.nbe.Engine.check_let_value.index
        x q w mid run).2 legal)
  obtain ⟨G', post, result⟩ := check hinv read below allows cell (bodyAt_of h)
  obtain ⟨D, rd, bd, use, T, u, V, ht, hu, hv, hd, hc⟩ := result
  have origin : (evalOrigin (engineWorld en) Δ G.handles env e).Allows Δ := evalOrigin_allows_of_env allows
  exact ⟨G', D, T, u, V, .of_engine (ho.toIn _) post, rd, by rw [post.sameD]; exact bd _ below,
    use Δ origin, ScopedEvidence.oreplay post.inv.frame.scopeEntry ht (LocalOrigin.refines_dep origin) (fun _ _ _ a => a),
    Evidence.replays hu origin, ScopedEvidence.oreplay post.inv.frame.scopeEntry hv (LocalOrigin.refines_dep origin) (fun _ _ _ a => a),
    Evidence.replays hd origin, ConversionEvidence.replays hc origin⟩

/-- For a written lambda the inferred type of its domain reduces to a
sort, and the fresh variable is given the evaluation of that domain. -/
theorem written_domain_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en a c out : nbe.Engine} {ty level : U32}
    {u dom : nbe.V} {env : nbe.EnvId} {σ : CEnv} {q q1 q2 rest : Cursor pureSignature}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (inf : writtenRunP (Twin.Body.Kernel.nbe.Engine.infer en true env ty) q (.Ok u, a) q1)
    (sort : writtenRunP (Twin.Body.Kernel.nbe.Engine.source_sort_level a u env ty) q1 (.Ok level, c) q2)
    (ev : writtenRunP (Twin.Body.Kernel.nbe.Engine.eval c env ty) q2 (.Ok dom, out) rest) :
    ∃ G' D T l, ReadbackPostIn (some .full) rows G Δ en out G' ∧
      ReadsVal (EngineRd out) dom D ∧ D.Below out.d.val ∧ (G'.handles.val dom).Allows Δ ∧
      Replays (engineWorld en) G'.locals Δ (.infer .full σ ty T) ∧
      Replays (engineWorld en) G'.locals Δ (.whnf T (.sort l)) ∧
      Replays (engineWorld en) G'.locals Δ (.eval σ ty D) := by
  obtain ⟨_, cut⟩ := body_prefix _ _ inf
  have legal1 := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, cut'⟩ := body_prefix _ _ sort
  have legal2 := allReplies_suffix (cut' ▸ legal1)
  obtain ⟨G1, p1, result⟩ := Knot.engine_infer_soundP (engineWorld en) o q legal
    hinv read below allows (bodyAt_of inf)
  obtain ⟨T, rv, bv, use, ht⟩ := result
  have origin : (evalOrigin (engineWorld en) Δ G.handles env ty).Allows Δ := evalOrigin_allows_of_env allows
  have au := use Δ origin
  obtain ⟨G2, p2, sorted⟩ := Knot.engine_source_sort_level_soundP (engineWorld en) o q1 legal1
    p1.inv rv (by rw [p1.sameD]; exact bv _ below) au (Physical.EnvAt.post p1 ⟨_, read, below, allows⟩)
    (infer_out_node origin ht) (bodyAt_of sort)
  obtain ⟨l, _, hs⟩ := sorted
  have p12 := p1.trans p2
  have ae : (G2.handles.env env).Allows Δ := by rw [p12.ghost.envOrigin read]; exact allows
  obtain ⟨G3, p3, evaluated⟩ := Knot.engine_eval_soundP (engineWorld en) o q2 legal2
    p12.inv (read.mono p12.ext) (by rw [p12.sameD]; exact below) ae (bodyAt_of ev)
  obtain ⟨D, rd, bd, useD, hd⟩ := evaluated
  have pre := p12.trans p3
  have ae3 : (G3.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin read]; exact allows
  have ad : (evalOrigin (engineWorld en) Δ G3.handles env ty).Allows Δ := evalOrigin_allows_of_env ae3
  exact ⟨G3, D, T, l, .of_engine (ho.toIn _) pre, rd, by rw [pre.sameD]; exact bd _ below,
    useD Δ ad, ScopedEvidence.oreplay p1.inv.frame.scopeEntry ht (LocalOrigin.refines_dep origin)
      (p2.trans p3).ghost.locals, Evidence.oreplay hs (LocalOrigin.refines_dep au) p3.ghost.locals,
    Evidence.replays hd ad⟩

/-- A have contributes a rigid variable at the current level. A let
contributes a neutral carrying its definition. In the latter case the
evaluation of the definition replays in the extended local table. -/
theorem written_bound_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {v : U32} {nd : Bool}
    {tv x : nbe.V} {D : CVal} {env : nbe.EnvId} {σ : CEnv} {q rest : Cursor pureSignature}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (rd : ReadsVal (EngineRd en) tv D) (bd : D.Below en.d.val) (ad : (G.handles.val tv).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : if nd then en.fresh en.d tv = .ok (x, out) ∧ rest = q
      else ∃ value mid qi,
        writtenRunP (Twin.Body.Kernel.nbe.Engine.eval en env v) q (.Ok value, mid) qi ∧
        writtenRunP (Twin.Body.Kernel.nbe.Engine.head_value mid (.Let value tv)) qi (x, out) rest) :
    ∃ G' X, ReadbackPostIn (some .full) rows G Δ en out G' ∧
      ReadsVal (EngineRd out) x X ∧ X.Below (en.d.val + 1) ∧ (G'.handles.val x).Allows Δ ∧
      AllReplies (LegalReply pureSessionProgram.closures o) rest ∧
      (if nd then X = .rigidVar en.d.val D
       else ∃ a, X = .neutral (.letVal a D) List.nil ∧ Replays (engineWorld en) G'.locals Δ (.eval σ v a)) := by
  split at h
  next hn =>
    obtain ⟨fresh, rfl⟩ := h
    obtain ⟨G1, pre, rx, ax⟩ := Inv.of_fresh hinv rd fresh
    refine ⟨G1, _, .of_engine (ho.toIn _) pre, rx,
      .neutral (.rigid (Nat.lt_succ_self _) (Physical.CVal.Below.mono (Nat.le_succ _) bd))
        (fun _ h => nomatch h), by rw [ax]; exact ad, legal, ?_⟩
    rw [ite_eq_left hn]
  next hn =>
    obtain ⟨value, mid, qi, ev, head⟩ := h
    obtain ⟨_, cut⟩ := body_prefix _ _ ev
    obtain ⟨_, cut'⟩ := body_prefix _ _ head
    have legal1 := allReplies_suffix (cut ▸ legal)
    have legal2 := allReplies_suffix (cut' ▸ legal1)
    obtain ⟨G1, pre, result⟩ := Knot.engine_eval_soundP (engineWorld en) o q legal
      hinv read below allows (bodyAt_of ev)
    obtain ⟨a, rv, bv, use, evidence⟩ := result
    have ae : (G1.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin read]; exact allows
    have origin : (evalOrigin (engineWorld en) Δ G1.handles env v).Allows Δ := evalOrigin_allows_of_env ae
    have av := use Δ origin
    have atv : (G1.handles.val tv).Allows Δ := by rw [pre.ghost.valOrigin rd]; exact ad
    unfold writtenRunP at head
    erw [Twin.Body.Kernel.nbe.Engine.head_value.eq_body] at head
    have wrap := (body_lift_ok head).1
    simp only [lift, bind_ok] at wrap
    obtain ⟨G2, post, rx, ax⟩ := Inv.of_neutral_let pre.inv rv (rd.mono pre.ext) av atv wrap
    refine ⟨G2, _, .of_engine (ho.toIn _) (pre.trans post), rx,
      .neutral (.letVal (Physical.CVal.Below.mono (Nat.le_succ _) (bv _ below))
        (Physical.CVal.Below.mono (Nat.le_succ _) bd)) (fun _ h => nomatch h),
      by rw [ax]; exact (LocalOrigin.join_allows_refines av atv).1, legal2, ?_⟩
    rw [ite_eq_right hn]
    exact ⟨a, rfl, Evidence.oreplay evidence (LocalOrigin.refines_dep origin) post.ghost.locals⟩

/-- Inspecting a written body type may populate the exact variable cache.
The selected write starts with the suffix left by that inspection. -/
theorem written_selectP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en m : nbe.Engine} {bt : U32} {view : nbe.View} {mask : U64} {used : Bool}
    {q q4 q5 : Cursor pureSignature}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (inspect : writtenRunP (Twin.Body.Kernel.nbe.View.mask view bt) q mask q4)
    (select : if mask = scope_backend.ALL_VARIABLES then
          writtenRunP (Twin.Body.Kernel.nbe.Engine.exact_vars en bt false) q4 m q5 ∧ writtenExactUse m bt = .ok (m, used)
        else m = en ∧ q5 = q4 ∧ used = (mask &&& 1#u64 != 0#u64)) :
    ReadbackPostIn (some .full) rows G Δ en m G ∧ AllReplies (LegalReply pureSessionProgram.closures o) q5 := by
  obtain ⟨_, cut⟩ := body_prefix _ _ inspect
  have valid := allReplies_suffix (cut ▸ legal)
  split at select
  · have wf := outer.store.terms.store
    have src := Leap.Host.Transfer.nbe.Engine.exact_vars_src wf.packed wf.extra wf.wide_masks valid select.1
    obtain ⟨_, cut'⟩ := body_prefix _ _ select.1
    exact ⟨.of_engine (outer.toIn _) (exact_vars_spec inv src).1, allReplies_suffix (cut' ▸ valid)⟩
  · obtain ⟨rfl, rfl, _⟩ := select
    exact ⟨.refl inv (outer.toIn _), valid⟩

/-- Written readback either retains the original let annotations or substitutes
the submitted value into the body type. Both alternatives keep the old cells. -/
theorem written_let_finishP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {ty v bt nm w : U32} {nd used : Bool}
    {q rest : Cursor pureSignature} {t : term.Terms}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (ht : ty.val < termLen en.t.scope) (hv : v.val < termLen en.t.scope)
    (hb : bt.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (write : if used then writtenRunP (Twin.Body.Kernel.term.Terms.node en.t (.Let ty v bt nm nd)) q (w, t) rest
       else writtenRunP (Twin.Body.Kernel.term.Terms.subst en.t bt v) q (w, t) rest) :
    ReadbackPostIn (some .full) rows G Δ en { en with t } G ∧ w.val < termLen t.scope ∧
      (termCell t.scope w.val = some (.Let ty v bt nm nd) ∨
       ∃ b a, RawTermDenotes (termCell t.scope) bt b ∧ RawTermDenotes (termCell t.scope) v a ∧
         RawTermDenotes (termCell t.scope) w (b.substOne a 0)) := by
  have ho := outer.toIn (some .full)
  obtain ⟨b, rb⟩ := ho.decodes hb
  obtain ⟨a, ra⟩ := ho.decodes hv
  split at write
  · obtain ⟨d, rd⟩ := ho.decodes ht
    have src := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem legal write
    obtain ⟨post, bound, found⟩ := ReadbackPostIn.node (A := some .full) inv ho (n := .Let ty v bt nm nd)
      ⟨d, a, b, rfl, rd, ra, rb⟩ (fun _ h => by cases h) src
    exact ⟨post, bound, .inl (Found.letE found)⟩
  · have src := (Leap.Host.Transfer.term.Terms.subst_src ho.store.terms.store legal write).1
    obtain ⟨growth, hu, bound⟩ := terms_subst_priv_ext (TermsPrivExt.of_base ho.store ho.levels ho.inst) rb ra src
    have post := ReadbackPostIn.of_write (A := some .full) inv ho growth (fun _ => MapKeep.of_u hu)
    obtain ⟨_, _, _, read⟩ := terms_subst_ok ho.store rb ra src
    exact ⟨post, bound, .inr ⟨b, a, rb.mono post.xN.cells, ra.mono post.xN.cells, read⟩⟩

/-- Evidence for the written part of a type query in any later world. Only
the terminal inference quotes a value. The surrounding binders reuse the
submitted domains and preserve the original annotations. -/
inductive WrittenEvidenceP (W : Layered.Nbe.World) (T : LocalTable) (Δ : Ctx) :
    Nat → CEnv → U32 → U32 → Prop where
  | leaf {d σ e w τ en} {G : Ghost} :
      Replays W T Δ (.infer .full σ e τ) →
      WorldExtends (engineWorld en) W → LocalTable.Grows G.locals T →
      (∀ g, MotiveQuote g en G Δ d τ w) → WrittenEvidenceP W T Δ d σ e w
  | lam {d σ e w ty b nm info bt u D A} :
      W.node e = some (.Lam ty b nm info) → W.node w = some (.Pi ty bt nm info) →
      Replays W T Δ (.infer .full σ ty A) → Replays W T Δ (.whnf A (.sort u)) →
      Replays W T Δ (.eval σ ty D) →
      WrittenEvidenceP W T Δ (d + 1) (σ.push (.rigidVar d D)) b bt →
      WrittenEvidenceP W T Δ d σ e w
  | letE {d σ e w ty v b nm nd bt u D A V X} :
      W.node e = some (.Let ty v b nm nd) →
      Replays W T Δ (.infer .full σ ty A) → Replays W T Δ (.whnf A (.sort u)) →
      Replays W T Δ (.infer .full σ v V) → Replays W T Δ (.eval σ ty D) →
      ConvReplays W T Δ D V →
      (if nd then X = .rigidVar d D
       else ∃ a, X = .neutral (.letVal a D) List.nil ∧ Replays W T Δ (.eval σ v a)) →
      WrittenEvidenceP W T Δ (d + 1) (σ.push X) b bt →
      (W.node w = some (.Let ty v bt nm nd) ∨
       ∃ out : nbe.Engine, WorldExtends (engineWorld out) W ∧
         ∃ rb rv, RawTermDenotes (termCell out.t.scope) bt rb ∧ RawTermDenotes (termCell out.t.scope) v rv ∧
           RawTermDenotes (termCell out.t.scope) w (rb.substOne rv 0)) →
      WrittenEvidenceP W T Δ d σ e w

theorem WrittenEvidenceP.avoids {W : Layered.Nbe.World} {T : LocalTable} {Δ : Ctx}
    {d : Nat} {σ : CEnv} {e w : U32} (ev : WrittenEvidenceP W T Δ d σ e w) :
    ∀ i, σ.cell i = none → Avoids W e i := by
  have push : ∀ (σ : CEnv) (v : CVal) (i : Nat), σ.cell i = none →
      (σ.push v).cell (i + 1) = none := fun σ v i h => by
    cases σ; simpa [CEnv.push, CEnv.cell, CEnv.cells] using h
  induction ev with
  | leaf inferred _ _ _ => exact avoids_of_infer_full inferred.derives_current
  | lam cell _ domain _ _ _ ih =>
    exact fun i hi => .lam cell (avoids_of_infer_full domain.derives_current i hi) (ih _ (push _ _ i hi))
  | letE cell domain _ value _ _ _ _ _ ih =>
    exact fun i hi => .letE cell (avoids_of_infer_full domain.derives_current i hi)
      (avoids_of_infer_full value.derives_current i hi) (ih _ (push _ _ i hi))

private def WrittenPostP (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en out : nbe.Engine)
    (σ : CEnv) (e w : U32) : Prop :=
  ∃ G', ReadbackPostIn (some .full) rows G Δ en out G' ∧ w.val < termLen out.t.scope ∧
    ∀ W T, WorldExtends (engineWorld out) W → LocalTable.Grows G'.locals T →
      WrittenEvidenceP W T Δ en.d.val σ e w

private def WrittenStepP (o : Option InputId) (rows : U32 → Option env.Decl) (raw : RawTerm) : Prop :=
  ∀ {G Δ en out env σ e w q rest}, LevelMapBaseOK en.t →
    Inv (engineWorld en) G Δ en → OuterOK rows en →
    EnvRep (EngineRd en) env σ → σ.Below en.d.val → (G.handles.env env).Allows Δ →
    RawTermDenotes (termCell en.t.scope) e raw → en.d.val + writtenDepth raw < 2 ^ 32 →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    writtenRunP (Twin.Body.Kernel.nbe.Engine.infer_written en env e) q (.Ok w, out) rest →
    WrittenPostP rows G Δ en out σ e w

private theorem written_popP {x d : U32} (inc : x.val = d.val + 1) : x.wrapping_sub 1#u32 = d := by
  apply UScalar.eq_of_val_eq
  rw [u32_sub_one_val (x := x) rfl (by omega), inc]
  omega

private theorem written_lam_stepP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {σ : CEnv}
    {e ty b nm w : U32} {info : U8} {q rest : Cursor pureSignature} {raw : RawTerm}
    (ih : WrittenStepP o rows raw)
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (cell : (engineWorld en).node e = some (.Lam ty b nm info))
    (ht : ty.val < termLen en.t.scope) (rb : RawTermDenotes (termCell en.t.scope) b raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once
        (env, ty, b, nm, info, e) en) q (.Ok w, out) rest) :
    WrittenPostP rows G Δ en out σ e w := by
  obtain ⟨_, a, _, _, c, _, dom, d, _, x, f, inner, next, bt, last, _, t,
    inf, sort, ev, fresh, ext, recur, node, rfl⟩ := infer_written_lambdaP h
  obtain ⟨G1, D, A, u, p1, rd, bd, ad, inferD, sortD, evalD⟩ :=
    written_domain_soundP inv outer read below allows legal inf sort ev
  obtain ⟨_, cut⟩ := body_prefix _ _ inf
  have good := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, cut⟩ := body_prefix _ _ sort
  have good := allReplies_suffix (cut ▸ good)
  obtain ⟨_, cut⟩ := body_prefix _ _ ev
  have good := allReplies_suffix (cut ▸ good)
  obtain ⟨G2, step, rx, ax⟩ := Inv.of_fresh p1.inv rd fresh
  have p2 := ReadbackPostIn.of_engine p1.outer step
  have pre := p1.trans p2
  have use : (G2.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin read]; exact allows
  have ax' : (G2.handles.val x).Allows Δ := by rw [ax]; exact ad
  let i := f.d.wrapping_add 1#u32
  have inc : i.val = en.d.val + 1 := by
    unfold i
    rw [pre.d, u32_add_one_val (by omega)]
  obtain ⟨G3, extPost, ri, ai⟩ := Inv.of_extend (pre.inv.with_depths i f.depth)
    (read.mono pre.ext) rx use ax' ext
  have p3 := ReadbackPostIn.of_engine (pre.outer.with_depths i f.depth) extPost
  have dn : next.d = i := p3.d
  have bi : (σ.push (.rigidVar d.d.val D)).Below next.d.val := by
    rw [dn, inc]
    exact Physical.CEnv.Below.push (Physical.CEnv.Below.mono (Nat.le_succ _) below)
      (.neutral (.rigid (by rw [p1.d]; omega)
        (Physical.CVal.Below.mono (by rw [p1.d]; omega) bd)) (fun _ hm => nomatch hm))
  obtain ⟨G4, p4, hb, body⟩ := ih
    ((flat.of_mapKeep (pre.map arcGetMutLaw)).of_mapKeep (p3.map arcGetMutLaw))
    p3.inv p3.outer.toOuter ri bi (ai Δ (LocalOrigin.join_allows_refines use ax').1)
    ((rb.mono pre.xN.cells).mono p3.xN.cells) (by rw [dn, inc]; omega) good recur
  have incLast : last.d.val = f.d.val + 1 := by rw [p4.d, dn, inc, pre.d]
  have pop := (p3.trans p4).redepth (en := f) (z := last.depth) rfl (written_popP incLast)
  have combined := pre.trans pop
  obtain ⟨_, cut⟩ := body_prefix _ _ recur
  have good := allReplies_suffix (cut ▸ good)
  have src := Leap.Host.Transfer.term.Terms.node_src pop.outer.store.terms.store pop.outer.levels.mem good node
  obtain ⟨dt, rdt⟩ := pop.outer.decodes (combined.lt (outer.toIn _) ht)
  obtain ⟨rt, rbt⟩ := pop.outer.decodes hb
  obtain ⟨post, bound, found⟩ := ReadbackPostIn.node pop.inv pop.outer (n := .Pi ty bt nm info)
    ⟨dt, rt, rfl, rdt, rbt⟩ (fun _ h => by cases h) src
  have full := combined.trans post
  refine ⟨G4, full, bound, ?_⟩
  intro W T hw hg
  have hw0 := (full.later hw hg).1
  have hg1 : LocalTable.Grows G1.locals T := fun _ _ _ h => hg _ _ _ (((p2.trans pop).trans post).ghost.locals _ _ _ h)
  have bodyEv := body W T (post.later hw hg).1 hg
  rw [dn, inc, p1.d] at bodyEv
  exact .lam (hw0.node _ _ cell) (hw.node _ _ (Found.pi found))
    (inferD.mono hw0 hg1) (sortD.mono hw0 hg1) (evalD.mono hw0 hg1) bodyEv

private theorem written_let_stepP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {σ : CEnv}
    {e ty v b nm w : U32} {nd : Bool} {q rest : Cursor pureSignature} {raw : RawTerm}
    (ih : WrittenStepP o rows raw)
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (cell : (engineWorld en).node e = some (.Let ty v b nm nd))
    (ht : ty.val < termLen en.t.scope) (hv : v.val < termLen en.t.scope)
    (rb : RawTermDenotes (termCell en.t.scope) b raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once
        (env, e, ty, v, nd, b, nm) en) q (.Ok w, out) rest) :
    WrittenPostP rows G Δ en out σ e w := by
  obtain ⟨tv, a, _, x, f, _, inner, next, bt, last, _, view, mask, _, m, _, used, t,
    check, bindX, ext, recur, inspect, write, rfl⟩ := infer_written_letP h
  obtain ⟨G1, D, A, u, V, p1, rd, bd, ad, inferD, sortD, inferV, evalD, conv⟩ :=
    written_value_soundP inv outer read below allows cell legal check
  obtain ⟨_, cut⟩ := body_prefix _ _ check
  have good := allReplies_suffix (cut ▸ legal)
  have ae : (G1.handles.env env).Allows Δ := by rw [p1.ghost.envOrigin read]; exact allows
  obtain ⟨G2, X, p2, rx, bx, ax, good, shape⟩ :=
    written_bound_soundP (nd := nd) (v := v) p1.inv p1.outer.toOuter (read.mono p1.ext)
      (by rw [p1.d]; exact below) ae rd bd ad good bindX
  have p12 := p1.trans p2
  have use : (G2.handles.env env).Allows Δ := by rw [p12.ghost.envOrigin read]; exact allows
  obtain ⟨G3, extPost, ri, ai⟩ := Inv.of_extend p12.inv (read.mono p12.ext) rx use ax ext
  have p3 := ReadbackPostIn.of_engine p12.outer extPost
  have pre := p12.trans p3
  let i := next.d.wrapping_add 1#u32
  have inc : i.val = en.d.val + 1 := by
    unfold i
    rw [pre.d, u32_add_one_val (by omega)]
  have bi : (σ.push X).Below i.val := by
    rw [inc]
    rw [p1.d] at bx
    exact Physical.CEnv.Below.push (Physical.CEnv.Below.mono (Nat.le_succ _) below) bx
  obtain ⟨G4, p4, hb, body⟩ := ih (en := { next with d := i }) (flat.of_mapKeep (pre.map arcGetMutLaw))
    (pre.inv.with_depths i next.depth) (pre.outer.with_depths i next.depth).toOuter
    ri bi (ai Δ (LocalOrigin.join_allows_refines use ax).1) (rb.mono pre.xN.cells)
    (show i.val + writtenDepth raw < 2 ^ 32 by omega) good recur
  have incLast : last.d.val = next.d.val + 1 := by
    have dn : last.d = i := p4.d
    rw [dn, inc, pre.d]
  have pop := p4.redepth (en := next) (z := last.depth) rfl (written_popP incLast)
  obtain ⟨_, cut⟩ := body_prefix _ _ recur
  have good := allReplies_suffix (cut ▸ good)
  obtain ⟨_, scan, select⟩ := inspect
  obtain ⟨pm, good⟩ := written_selectP pop.inv pop.outer.toOuter good scan select
  have combined := (pre.trans pop).trans pm
  obtain ⟨post, bound, result⟩ := written_let_finishP (ty := ty) (v := v) (bt := bt)
    (nm := nm) (nd := nd) (used := used) pm.inv pm.outer.toOuter
    (combined.lt (outer.toIn _) ht) (combined.lt (outer.toIn _) hv) (pm.lt pop.outer hb) good write
  have full := combined.trans post
  refine ⟨G4, full, bound, ?_⟩
  intro W T hw hg
  have hw0 := (full.later hw hg).1
  have hg2 : LocalTable.Grows G2.locals T := fun _ _ _ h => hg _ _ _ ((p3.trans pop).ghost.locals _ _ _ h)
  have hg1 : LocalTable.Grows G1.locals T := fun _ _ _ h => hg2 _ _ _ (p2.ghost.locals _ _ _ h)
  have bodyEv := body W T ((pm.trans post).later hw hg).1 hg
  change WrittenEvidenceP W T Δ i.val _ _ _ at bodyEv
  rw [inc] at bodyEv
  refine .letE (hw0.node _ _ cell) (inferD.mono hw0 hg1) (sortD.mono hw0 hg1)
    (inferV.mono hw0 hg1) (evalD.mono hw0 hg1) (conv.mono hw0 hg1) ?_ bodyEv ?_
  · split at shape
    next hnd => rw [ite_eq_left hnd, shape, p1.d]
    next hnd =>
      rw [ite_eq_right hnd]
      obtain ⟨val, eq, ev⟩ := shape
      exact ⟨val, eq, ev.mono (((((p2.trans p3).trans pop).trans pm).trans post).later hw hg).1 hg2⟩
  · rcases result with found | subst
    · exact .inl (hw.node _ _ found)
    · exact .inr ⟨{ m with t }, hw, subst⟩

private theorem written_stepsP (o : Option InputId) (rows : U32 → Option env.Decl)
    (n : Nat) (raw : RawTerm) (depth : writtenDepth raw = n) : WrittenStepP o rows raw := by
  induction n using Nat.strong_induction_on generalizing raw with
  | ind n ih =>
    intro G Δ en out env σ e w q rest flat inv outer read below allows rawRead room legal run
    obtain ⟨_, _, legal1, path⟩ := infer_written_casesP inv outer legal run
    rcases path with ⟨_, _, _, inf, quote⟩ | ⟨mid, _, last, beat, _, rfl, guarded⟩
    · obtain ⟨_, cut⟩ := body_prefix _ _ inf
      obtain ⟨G1, τ, post, bound, ev, motive⟩ := written_leaf_soundP flat inv outer read below allows legal1 inf
        (allReplies_suffix (cut ▸ legal1)) quote
      exact ⟨G1, post, bound, fun W T hw hg => .leaf (ev.mono (post.later hw hg).1 hg) hw hg motive⟩
    obtain ⟨_, cut⟩ := body_prefix _ _ beat
    have legal2 := allReplies_suffix (cut ▸ legal1)
    have pre := ReadbackPostIn.of_engine (outer.toIn (some .full)) (inv.of_heartbeatP (bodyAt_of beat))
    let i := mid.depth.wrapping_add 1#u32
    let inside := { mid with depth := i }
    have inv1 := pre.inv.with_depths mid.d i
    have outer1 := (pre.outer.with_depths mid.d i).toOuter
    have flat1 := flat.of_mapKeep (pre.map arcGetMutLaw)
    have r1 : EnvRep (EngineRd inside) env σ := read.mono pre.ext
    have b1 : σ.Below inside.d.val := by change σ.Below mid.d.val; rw [pre.d]; exact below
    have a1 : (G.handles.env env).Allows Δ := allows
    have inner : WrittenPostP rows G Δ inside last σ e w := by
      rcases guarded with ⟨ty, b, nm, info, cell, call⟩ | ⟨ty, v, b, nm, nd, cell, call⟩
      · obtain ⟨_, rb, rfl, ht, hb⟩ := written_lam_read rawRead cell
        have step : WrittenStepP o rows rb := ih (writtenDepth rb) (by rw [← depth, writtenDepth]; omega) rb rfl
        exact written_lam_stepP (en := inside) step flat1 inv1 outer1 r1 b1 a1 (pre.wx.node _ _ cell)
          (pre.lt (outer.toIn _) (rawTermDenotes_lt outer.store.terms.store ht)) (hb.mono pre.xN.cells)
          (by change mid.d.val + _ < _; rw [pre.d]; exact room) legal2 call
      · obtain ⟨_, _, rb, rfl, ht, hv, hb⟩ := written_let_read rawRead cell
        have step : WrittenStepP o rows rb := ih (writtenDepth rb) (by rw [← depth, writtenDepth]; omega) rb rfl
        exact written_let_stepP (en := inside) step flat1 inv1 outer1 r1 b1 a1 (pre.wx.node _ _ cell)
          (pre.lt (outer.toIn _) (rawTermDenotes_lt outer.store.terms.store ht))
          (pre.lt (outer.toIn _) (rawTermDenotes_lt outer.store.terms.store hv)) (hb.mono pre.xN.cells)
          (by change mid.d.val + _ < _; rw [pre.d]; exact room) legal2 call
    obtain ⟨G1, post, bound, evidence⟩ := inner
    have popped := post.redepth (en := mid) (z := last.depth.wrapping_sub 1#u32) rfl post.d
    refine ⟨G1, pre.trans popped, bound, ?_⟩
    rw [← pre.d]
    exact evidence

/-- The recursive worker returns evidence for each written binder and the
quoted leaf. Closing the root environment rules out every loose variable. -/
theorem infer_query_evidenceP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {e w : U32} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK en.t) (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hd : en.d = 0#u32) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.infer_query en e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_query en e).entry q = .ok ((.Ok w, out), rest)) :
    ∃ G', ReadbackPostIn (some .full) rows G Δ en out G' ∧ out.locals = en.locals ∧
      w.val < termLen out.t.scope ∧ (∀ i, Avoids (engineWorld en) e i) ∧
      ∀ W T, WorldExtends (engineWorld out) W → LocalTable.Grows G'.locals T →
        WrittenEvidenceP W T Δ en.d.val CEnv.empty e w := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_query.eq_body] at h
  obtain ⟨⟨ri, mid⟩, _, run, verdict⟩ := body_bind_ok h
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at verdict
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP verdict
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨raw, read⟩ := ho.decodes he
  have room : en.d.val + writtenDepth raw < 2 ^ 32 := by
    rw [hd, show (0#u32).val = 0 from rfl, Nat.zero_add]
    exact writtenDepth_lt read
  obtain ⟨G', post, bound, ev⟩ :=
    written_stepsP o rows _ raw rfl flat hinv ho root CEnv.Below.root allows read room legal run
  have now := ev (engineWorld out) G'.locals (.refl _) (fun _ _ _ a => a)
  have old : Avoids (engineWorld en) e raw.looseBound := avoids_of_raw (fun _ _ h => h) read _
    (fun occ => Nat.lt_irrefl _ (RawTerm.occurs_lt raw _ occ))
  exact ⟨G', post, post.sameLocals, bound, fun i => Avoids.of_world post.wx old i
    (now.avoids i (by simp [CEnv.empty, CEnv.cell, CEnv.cells])), ev⟩

private def WrittenRefusal (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en out : nbe.Engine) : Prop :=
  ∃ G', ReadbackPostIn (some .full) rows G Δ en out G' ∧ FailureAt G' Δ out

private def WrittenRefusalStep (o : Option InputId) (rows : U32 → Option env.Decl) (raw : RawTerm) : Prop :=
  ∀ {G Δ en out env σ e f q rest}, LevelMapBaseOK en.t →
    Inv (engineWorld en) G Δ en → OuterOK rows en →
    EnvRep (EngineRd en) env σ → σ.Below en.d.val → (G.handles.env env).Allows Δ →
    RawTermDenotes (termCell en.t.scope) e raw → en.d.val + writtenDepth raw < 2 ^ 32 →
    AllReplies (LegalReply pureClosures o) q →
    writtenRunP (Twin.Body.Kernel.nbe.Engine.infer_written en env e) q (.Err f, out) rest →
    WrittenRefusal rows G Δ en out

private theorem writtenAnnotateP {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en stop mid out : nbe.Engine} {tv : nbe.V} {u f : nbe.Fail} {e : U32}
    (post : ReadbackPostIn (some .full) rows G Δ en stop G')
    (hf : FailureAt G' Δ stop) (htv : ValAt G' Δ (EngineRd stop) stop.d tv)
    (binder : nbe.diagnostic.Engine.binder_failure stop tv = Result.ok (u, mid))
    (source : nbe.diagnostic.Engine.source_binder mid e = Result.ok (f, out)) :
    WrittenRefusal rows G Δ en out := by
  have pre := ReadbackPostIn.of_engine post.outer (EnginePost.of_binder_failure post.inv binder)
  have failure : FailureAt G' Δ mid := by
    have kept := binder_failure_failureOK hf htv binder
    obtain ⟨_, rfl⟩ := binder_failure_engine_eq binder
    exact kept
  obtain ⟨added, err⟩ := infer_written_source_frameIn pre.inv pre.outer failure source
  exact ⟨G', (post.trans pre).trans added, err⟩

private theorem writtenLamRefusalP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {σ : CEnv}
    {e ty b nm : U32} {f : nbe.Fail} {info : U8} {q rest : Cursor pureSignature} {raw : RawTerm}
    (ih : WrittenRefusalStep o rows raw)
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (rb : RawTermDenotes (termCell en.t.scope) b raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once
        (env, ty, b, nm, info, e) en) q (.Err f, out) rest) :
    WrittenRefusal rows G Δ en out := by
  unfold writtenRunP at h
  erw [Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.member
    ((env, ty, b, nm, info, e), en)
  change body.evalWith calls body.entry q = .ok ((.Err f, out), rest) at run
  unfold body Twin.Body.Kernel.nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.member at run
  obtain ⟨⟨ri, a⟩, q1, inf, run⟩ := bind_body_ok run
  obtain ⟨G1, p1, result⟩ := Knot.engine_infer_soundP (engineWorld en) o q legal
    inv read below allows (bodyAt_of inf)
  cases ri
  case Err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨G1, .of_engine (outer.toIn _) p1, FailureAt.of_engineIn (outer.toIn (some .full)) p1 result⟩
  obtain ⟨_, rv, bv, use, ht⟩ := result
  obtain ⟨_, cut⟩ := body_prefix _ _ inf
  have l1 := allReplies_suffix (cut ▸ legal)
  have origin : (evalOrigin (engineWorld en) Δ G.handles env ty).Allows Δ := evalOrigin_allows_of_env allows
  obtain ⟨⟨rs, c⟩, q2, sort, run⟩ := bind_body_ok run
  obtain ⟨G2, p2, sorted⟩ := Knot.engine_source_sort_level_soundP (engineWorld en) o q1 l1
    p1.inv rv (by rw [p1.sameD]; exact bv _ below) (use Δ origin) (Physical.EnvAt.post p1 ⟨_, read, below, allows⟩)
    (infer_out_node origin ht) (bodyAt_of sort)
  have p12 := p1.trans p2
  cases rs
  case Err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨G2, .of_engine (outer.toIn _) p12, FailureAt.of_engineIn (outer.toIn (some .full)) p12 sorted⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ sort
  have l2 := allReplies_suffix (cut ▸ l1)
  obtain ⟨⟨res, d⟩, q3, ev, run⟩ := bind_body_ok run
  have ae : (G2.handles.env env).Allows Δ := by rw [p12.ghost.envOrigin read]; exact allows
  obtain ⟨G3, p3, evaluated⟩ := Knot.engine_eval_soundP (engineWorld en) o q2 l2
    p12.inv (read.mono p12.ext) (by rw [p12.sameD]; exact below) ae (bodyAt_of ev)
  have p123 := p12.trans p3
  have pd := ReadbackPostIn.of_engine (outer.toIn (some .full)) p123
  cases res
  case Err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact ⟨G3, pd, FailureAt.of_engineIn (outer.toIn (some .full)) p123 evaluated⟩
  rename_i dom
  obtain ⟨D, rd, bd, useD, _⟩ := evaluated
  have ae3 : (G3.handles.env env).Allows Δ := by rw [pd.ghost.envOrigin read]; exact allows
  have ad := useD Δ (evalOrigin_allows_of_env ae3)
  obtain ⟨_, cut⟩ := body_prefix _ _ ev
  have l3 := allReplies_suffix (cut ▸ l2)
  obtain ⟨⟨res, after⟩, _, under, run⟩ := MBody.evalWith_bind_ok run
  cases res
  case Ok =>
    obtain ⟨_, _, _, run⟩ := bind_body_ok run
    cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)).1
  obtain ⟨⟨_, _⟩, source, fin⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨⟨x, freshEn⟩, fresh, under⟩ := bind_lift_ok under
  obtain ⟨i, hi, under⟩ := bind_lift_ok under
  obtain ⟨⟨res, last⟩, _, call, under⟩ := bind_call_ok under
  obtain ⟨_, dec, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok under).1
  obtain ⟨_, test, finish⟩ := bind_eq_ok finish
  cases res
  case Ok =>
    cases Result.ok_injective test
    cases (Prod.mk.inj (Result.ok_injective finish)).1
  cases Result.ok_injective test
  obtain ⟨⟨_, _⟩, binder, finish⟩ := bind_eq_ok finish
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  cases Result.ok_injective dec
  obtain ⟨inner, next, ext, recur⟩ := written_lambda_extendP (env := env) (b := b)
    (en := { freshEn with d := i }) (x := x) (localRun _ _ _ _ _ call)
  obtain ⟨G4, step, rx, ax⟩ := Inv.of_fresh pd.inv rd fresh
  have p4 := ReadbackPostIn.of_engine pd.outer step
  have pre := pd.trans p4
  have inc : i.val = en.d.val + 1 := by
    rw [← Result.ok_injective hi]
    change (freshEn.d.wrapping_add 1#u32).val = _
    rw [pre.d, u32_add_one_val (by omega)]
  have allow : (G4.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin read]; exact allows
  have ax' : (G4.handles.val x).Allows Δ := by rw [ax]; exact ad
  obtain ⟨G5, ex, ri, ai⟩ := Inv.of_extend (pre.inv.with_depths i freshEn.depth)
    (read.mono pre.ext) rx allow ax' ext
  have p5 := ReadbackPostIn.of_engine (pre.outer.with_depths i freshEn.depth) ex
  have dn : next.d = i := p5.d
  have bi : (σ.push (.rigidVar d.d.val D)).Below next.d.val := by
    rw [dn, inc]
    exact Physical.CEnv.Below.push (Physical.CEnv.Below.mono (Nat.le_succ _) below)
      (.neutral (.rigid (by rw [pd.d]; omega)
        (Physical.CVal.Below.mono (by omega) (bd _ below))) (fun _ hm => nomatch hm))
  obtain ⟨G6, p6, hf⟩ := ih ((flat.of_mapKeep (pre.map arcGetMutLaw)).of_mapKeep (p5.map arcGetMutLaw))
    p5.inv p5.outer.toOuter ri bi (ai Δ (LocalOrigin.join_allows_refines allow ax').1)
    ((rb.mono pre.xN.cells).mono p5.xN.cells) (by rw [dn, inc]; omega) l3 recur
  have incLast : last.d.val = freshEn.d.val + 1 := by rw [p6.d, dn, inc, pre.d]
  have back := (p5.trans p6).redepth (en := freshEn) (z := last.depth) rfl (written_popP incLast)
  have value : ValAt G3 Δ (EngineRd d) d.d dom :=
    ⟨D, rd, by rw [pd.d]; exact bd _ below, ad⟩
  exact writtenAnnotateP (pre.trans back) hf
    (by rw [(p4.trans back).d]; exact ValAt.mono (p4.trans back).ext (p4.trans back).ghost value)
    binder source

private theorem writtenLetRefusalP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {env : nbe.EnvId} {σ : CEnv}
    {e ty v b nm : U32} {f : nbe.Fail} {nd : Bool} {q rest : Cursor pureSignature} {raw : RawTerm}
    (ih : WrittenRefusalStep o rows raw)
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (read : EnvRep (EngineRd en) env σ) (below : σ.Below en.d.val) (allows : (G.handles.env env).Allows Δ)
    (cell : (engineWorld en).node e = some (.Let ty v b nm nd))
    (rb : RawTermDenotes (termCell en.t.scope) b raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : writtenRunP
      (Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once
        (env, e, ty, v, nd, b, nm) en) q (.Err f, out) rest) :
    WrittenRefusal rows G Δ en out := by
  unfold writtenRunP at h
  erw [Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.eq_body] at h
  obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ h
  let body := Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.member
    ((env, e, ty, v, nd, b, nm), en)
  change MBody.evalWith calls body body.entry q = .ok ((.Err f, out), rest) at run
  unfold body Twin.Body.Kernel.nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.member at run
  obtain ⟨⟨r, a⟩, q1, checked, run⟩ := bind_body_ok run
  cases r
  case Err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    have check : CheckLetValueSpec (engineWorld en) (fun a i x y z =>
        bodyAt (Twin.Body.Kernel.nbe.Engine.check_let_value a i x y z) q) :=
      Knot.of_post.Engine_check_let_value (fun x w mid run =>
        (Knot.evaluator_twin_spec (engineWorld en) o Twin.Body.Kernel.nbe.Engine.check_let_value.index
          x q w mid run).2 legal)
    obtain ⟨G1, pre, result⟩ := check inv read below allows cell (bodyAt_of checked)
    exact ⟨G1, .of_engine (outer.toIn _) pre, FailureAt.of_engineIn (outer.toIn (some .full)) pre result⟩
  rename_i tv
  obtain ⟨G1, D, _, _, _, p1, rd, bd, ad, _⟩ :=
    written_value_soundP inv outer read below allows cell legal checked
  obtain ⟨_, cut⟩ := body_prefix _ _ checked
  have good := allReplies_suffix (cut ▸ legal)
  have ae : (G1.handles.env env).Allows Δ := by rw [p1.ghost.envOrigin read]; exact allows
  obtain ⟨s, q2, branch, run⟩ := MBody.evalWith_bind_ok run
  have shape : match s with
    | .inl (f, dom, x) => dom = tv ∧
      if nd then a.fresh a.d tv = .ok (x, f) ∧ q2 = q1
      else ∃ value mid qi,
        writtenRunP (Twin.Body.Kernel.nbe.Engine.eval a env v) q1 (.Ok value, mid) qi ∧
        writtenRunP (Twin.Body.Kernel.nbe.Engine.head_value mid (.Let value tv)) qi (x, f) q2
    | .inr p => WrittenRefusal rows G Δ en p.2 := by
    by_cases hn : nd = true
    · replace branch := (evalWith_dite_pos hn).symm.trans branch
      obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok branch
      obtain ⟨⟨_, _⟩, fresh, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      simp only [hn, ite_true]
      exact ⟨trivial, fresh, trivial⟩
    · replace branch := (evalWith_dite_neg hn).symm.trans branch
      obtain ⟨⟨r, mid⟩, qi, ev, branch⟩ := bind_body_ok branch
      cases r with
      | Err _ =>
        obtain ⟨step, _⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective step
        obtain ⟨G2, p2, failed⟩ := Knot.engine_eval_soundP (engineWorld a) o q1 good
          p1.inv (read.mono p1.ext) (by rw [p1.d]; exact below) ae (bodyAt_of ev)
        exact ⟨G2, p1.trans (.of_engine p1.outer p2), FailureAt.of_engineIn p1.outer p2 failed⟩
      | Ok value =>
        obtain ⟨⟨_, _⟩, _, head, branch⟩ := bind_body_ok branch
        obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective step
        simp only [hn]
        exact ⟨trivial, value, mid, qi, ev, head⟩
  rcases s with ⟨f, dom, x⟩ | ⟨r, _⟩
  case inr =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact shape
  obtain ⟨hd, shape⟩ := shape
  change dom = tv at hd
  subst dom
  obtain ⟨⟨inner, next⟩, ext, run⟩ := bind_lift_ok run
  obtain ⟨_, push, run⟩ := bind_lift_ok run
  cases Result.ok_injective push
  obtain ⟨⟨res, last⟩, q3, call, run⟩ := bind_call_ok run
  obtain ⟨_, pop, run⟩ := bind_lift_ok run
  cases Result.ok_injective pop
  cases res
  case Ok =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := bind_body_ok run
    obtain ⟨⟨_, used⟩, _, _, run⟩ := MBody.evalWith_bind_ok run
    cases used <;> (obtain ⟨_, _, _, run⟩ := bind_body_ok run
                    cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)).1)
  obtain ⟨⟨_, _⟩, binder, fin⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  obtain ⟨⟨_, _⟩, source, fin⟩ := bind_eq_ok fin
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have recur := localRun _ _ _ _ _ call
  obtain ⟨G2, X, p2, rx, bx, ax, good, _⟩ :=
    written_bound_soundP (nd := nd) (v := v) p1.inv p1.outer.toOuter (read.mono p1.ext)
      (by rw [p1.d]; exact below) ae rd bd ad good shape
  have p12 := p1.trans p2
  have use : (G2.handles.env env).Allows Δ := by rw [p12.ghost.envOrigin read]; exact allows
  obtain ⟨G3, extPost, ri, ai⟩ := Inv.of_extend p12.inv (read.mono p12.ext) rx use ax ext
  have p3 := ReadbackPostIn.of_engine p12.outer extPost
  have pre := p12.trans p3
  let i := next.d.wrapping_add 1#u32
  have inc : i.val = en.d.val + 1 := by
    unfold i
    rw [pre.d, u32_add_one_val (by omega)]
  have bi : (σ.push X).Below i.val := by
    rw [inc]
    rw [p1.d] at bx
    exact Physical.CEnv.Below.push (Physical.CEnv.Below.mono (Nat.le_succ _) below) bx
  obtain ⟨G4, p4, failed⟩ := ih (en := { next with d := i }) (flat.of_mapKeep (pre.map arcGetMutLaw))
    (pre.inv.with_depths i next.depth) (pre.outer.with_depths i next.depth).toOuter
    ri bi (ai Δ (LocalOrigin.join_allows_refines use ax).1) (rb.mono pre.xN.cells)
    (show i.val + writtenDepth raw < 2 ^ 32 by omega) good recur
  have incLast : last.d.val = next.d.val + 1 := by
    have dn : last.d = i := p4.d
    rw [dn, inc, pre.d]
  have back := p4.redepth (en := next) (z := last.depth) rfl (written_popP incLast)
  have value : ValAt G1 Δ (EngineRd a) a.d tv := ⟨D, rd, bd, ad⟩
  have restPost := (p2.trans p3).trans back
  exact writtenAnnotateP (pre.trans back) failed
    (by rw [restPost.d]; exact ValAt.mono restPost.ext restPost.ghost value) binder source

private theorem writtenRefusalStepsP (o : Option InputId) (rows : U32 → Option env.Decl)
    (n : Nat) (raw : RawTerm) (depth : writtenDepth raw = n) : WrittenRefusalStep o rows raw := by
  induction n using Nat.strong_induction_on generalizing raw with
  | ind n ih =>
    intro G Δ en out env σ e f q rest flat inv outer read below allows rawRead room legal run
    unfold writtenRunP at run
    rw [Twin.Body.Kernel.nbe.Engine.infer_written.eq_body] at run
    obtain ⟨calls, localRun, run⟩ := Body.mutual_local_run _ run
    change (Twin.Body.Kernel.nbe.Engine.infer_written.member (en, env, e)).evalWith calls
      (Twin.Body.Kernel.nbe.Engine.infer_written.member (en, env, e)).entry q = .ok ((.Err f, out), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.infer_written.member at run
    obtain ⟨vw, view, run⟩ := bind_lift_ok run
    obtain ⟨nv, _, decoded, run⟩ := bind_body_ok run
    have tv : vw.t = en.t := by
      unfold nbe.Engine.view at view
      cases Result.ok_injective view
      rfl
    have got := Transfer.nbe.View.view_node_src (by rw [tv]; exact outer.store.terms.store.packed)
      (by rw [tv]; exact outer.store.terms.store.extra) legal decoded
    obtain ⟨node, cell, _, _, lam, _, letE, _⟩ := view_node_world inv.world view got
    obtain ⟨_, cut⟩ := body_prefix _ _ decoded
    have valid := allReplies_suffix (cut ▸ legal)
    cases nv with
    | Lam ty b nm info | Let ty _ b nm info =>
      obtain ⟨⟨res, mid⟩, next, beat, run⟩ := bind_body_ok run
      have step := inv.of_heartbeatP (bodyAt_of beat)
      have pre := ReadbackPostIn.of_engine (outer.toIn (some .full)) step
      cases res with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        exact ⟨G, pre, FailureAt.of_engineIn (outer.toIn (some .full)) step
          (FailureIn.of_plain (heartbeat_errP (bodyAt_of beat)))⟩
      | Ok _ =>
        obtain ⟨_, cut⟩ := body_prefix _ _ beat
        have good := allReplies_suffix (cut ▸ valid)
        obtain ⟨i, _, run⟩ := bind_lift_ok run
        by_cases over : i > mid.depth_limit
        · replace run := (evalWith_dite_pos over).symm.trans run
          obtain ⟨d, _, fin⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
          obtain ⟨⟨_, _⟩, fail, fin⟩ := bind_eq_ok fin
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          have p := EnginePost.of_fail_depth_limit (pre.inv.with_depths mid.d d) fail
          have post := ReadbackPostIn.of_engine (pre.outer.with_depths mid.d d) p
          exact ⟨G, pre.trans (post.redepth (en := mid) (z := _) rfl post.d),
            FailureAt.of_engineIn (pre.outer.with_depths mid.d d) p (FailureIn.of_plain (fail_depth_limit_plain fail))⟩
        · replace run := (evalWith_dite_neg over).symm.trans run
          obtain ⟨⟨res, last⟩, _, cb, run⟩ := bind_call_ok run
          obtain ⟨d, _, fin⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          let inside := { mid with depth := i }
          have inv1 := pre.inv.with_depths mid.d i
          have outer1 := (pre.outer.with_depths mid.d i).toOuter
          have flat1 := flat.of_mapKeep (pre.map arcGetMutLaw)
          have r1 : EnvRep (EngineRd inside) env σ := read.mono pre.ext
          have b1 : σ.Below inside.d.val := by change σ.Below mid.d.val; rw [pre.d]; exact below
          have inner : WrittenRefusal rows G Δ inside last := by
            first
            | rw [letE _ _ _ _ _ rfl] at cell
              obtain ⟨_, _, rb, rfl, _, _, hb⟩ := written_let_read rawRead cell
              have recStep : WrittenRefusalStep o rows rb := ih (writtenDepth rb) (by rw [← depth, writtenDepth]; omega) rb rfl
              exact writtenLetRefusalP (en := inside) recStep flat1 inv1 outer1 r1 b1 allows
                (pre.wx.node _ _ cell) (hb.mono pre.xN.cells)
                (by change mid.d.val + _ < _; rw [pre.d]; exact room) good (localRun _ _ _ _ _ cb)
            | rw [lam _ _ _ _ rfl] at cell
              obtain ⟨_, rb, rfl, _, hb⟩ := written_lam_read rawRead cell
              have recStep : WrittenRefusalStep o rows rb := ih (writtenDepth rb) (by rw [← depth, writtenDepth]; omega) rb rfl
              exact writtenLamRefusalP (en := inside) (e := e) (ty := ty) (nm := nm) (info := info) recStep flat1 inv1 outer1 r1 b1 allows
                (hb.mono pre.xN.cells) (by change mid.d.val + _ < _; rw [pre.d]; exact room)
                good (localRun _ _ _ _ _ cb)
          obtain ⟨G1, post, hf⟩ := inner
          exact ⟨G1, pre.trans (post.redepth (en := mid) (z := d) rfl post.d), hf⟩
    | _ =>
      obtain ⟨⟨ri, mid⟩, qi, inf, run⟩ := bind_body_ok run
      obtain ⟨G1, step, result⟩ := Knot.engine_infer_soundP (engineWorld en) o _ valid
        inv read below allows (bodyAt_of inf)
      have pre := ReadbackPostIn.of_engine (outer.toIn (some .full)) step
      cases ri with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        exact ⟨G1, pre, FailureAt.of_engineIn (outer.toIn (some .full)) step result⟩
      | Ok v =>
        obtain ⟨ty, rv, bv, use, _⟩ := result
        have hv : ValAt G1 Δ (EngineRd mid) mid.d v :=
          ⟨ty, rv, by rw [step.sameD]; exact bv _ below, use Δ (evalOrigin_allows_of_env allows)⟩
        obtain ⟨_, cut⟩ := body_prefix _ _ inf
        obtain ⟨G2, post, _, fail⟩ := workerQuote_frameP (flat.of_mapKeep (pre.map arcGetMutLaw))
          pre.inv pre.outer.toOuter hv (allReplies_suffix (cut ▸ valid)) (MBody.evalWith_ofBody_ok run)
        exact ⟨G2, pre.trans post, fail f rfl⟩

/-- The worker can retry after a diagnostic. Inference and diagnostic readback
both preserve the session frame, including on a refusal. -/
theorem infer_query_readbackP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {e : U32} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (flat : LevelMapBaseOK en.t) (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hd : en.d = 0#u32) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.infer_query en e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_query en e).entry q = .ok ((r, out), rest)) :
    ∃ G', ReadbackPostIn (some .full) rows G Δ en out G' ∧ (∀ w, r = .Ok w → w.val < termLen out.t.scope) := by
  cases r with
  | Ok w =>
    obtain ⟨G', post, _, bound, _⟩ := infer_query_evidenceP flat hinv ho hd he legal h
    exact ⟨G', post, fun _ hw => by cases hw; exact bound⟩
  | Err err =>
    rw [Twin.Body.Kernel.nbe.Engine.infer_query.eq_body] at h
    obtain ⟨⟨ri, mid⟩, _, run, verdict⟩ := body_bind_ok h
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L025_0.eq_body] at verdict
    cases ri with
    | Ok _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok verdict).1)).1
    | Err f =>
      have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
      have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
      obtain ⟨raw, read⟩ := ho.decodes he
      have room : en.d.val + writtenDepth raw < 2 ^ 32 := by
        rw [hd, show (0#u32).val = 0 from rfl, Nat.zero_add]
        exact writtenDepth_lt read
      obtain ⟨G1, pre, failure⟩ := writtenRefusalStepsP o rows _ raw rfl flat hinv ho root
        CEnv.Below.root allows read room legal run
      obtain ⟨_, cut⟩ := body_prefix _ _ run
      have exc : WorkerExceptionReadback o rows := workerException_frameP workerDiagnosticExpr_frameP
      obtain ⟨G2, post, _⟩ := workerVerdict_frameP (α := U32) (r := .Err f) exc pre.inv pre.outer.toOuter
        (flat.of_mapKeep (pre.map arcGetMutLaw)) (fun _ _ => failure) (allReplies_suffix (cut ▸ legal)) verdict
      exact ⟨G2, pre.trans post, fun _ h => by cases h⟩

open Leap.SessionTheory (CtxEquiv SubstEquiv substEquiv_extend)

/-- The inferred type must read back under the environment of the written
binders. In the empty environment this is the query inference motive. -/
private def WrittenMeaning (W : Layered.Nbe.World) (T : LocalTable) (Δ : Ctx) (d : Nat) (σ : CEnv)
    (e w : U32) : Prop :=
  ∀ (g : GenContextC) (Δ' : Ctx) (L : LogicalWorld),
    OFrame T Δ (.dependent Δ.context) Δ' →
    WorldAgreesC W g (fun c => CCtxNames W.node Δ' c ∨ CEnvNames W.node σ c ∨ CTermNames W.node e c) L →
    L.ps = Δ.params → L.unsafe_ = false → TermLevelsIn W Δ.params w →
    ∀ {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n),
      QuoteFrame W L Δ' d Γ ρ Ξ φ sub → LocalsOK W L Γ ρ Δ'.locals →
      σ.Below d → σ.noSubst = true →
      CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) →
      ∃ (e' : Expr L.ζ L.ps.length k) (T' : Expr L.ζ L.ps.length n),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧ ExprProjTeleOK L.E L.B L.nodes e e' ∧
        (L.E[Γ] ⊢ e'.subst sub : T') ∧
        (∀ e₂ : Expr L.ζ L.ps.length k, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
          L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T') ∧
        ReadsBack L Γ Ξ φ sub w T'

private theorem writtenLeafMeaning {W : Layered.Nbe.World} {T : LocalTable} {Δ : Ctx}
    {d : Nat} {σ : CEnv} {e w : U32} {τ : CVal} {en : nbe.Engine} {G : Ghost}
    (hus : Δ.unsafe_ = false) (hR : Replays W T Δ (.infer .full σ e τ))
    (hX : WorldExtends (engineWorld en) W) (hT : LocalTable.Grows G.locals T)
    (hm : ∀ g, MotiveQuote g en G Δ d τ w) : WrittenMeaning W T Δ d σ e w := by
  intro g Δ' L hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr hlocOK below noSubst rep
  have hfr0 := hfr
  obtain ⟨hΓ, hctx, hsub, hfa, -, hrig, -⟩ := hfr
  have hMI : MotiveInferFull W g Δ' σ e τ := derives_sound hL.knownMatch (hR Δ' hO)
  obtain ⟨-, e', T', hd, hp, hRepT, hty, halt⟩ := hMI.2 (hO.2.2.2.1.trans hus) L hL (hps.trans hO.2.1.symm) hu
    d Γ ρ Ξ φ sub hΓ hctx hsub hrig hlocOK below noSubst hfa rep
  have hLq : WorldAgreesC W g (fun c => CValNames W.node τ c ∨ CCtxNames W.node Δ' c) L :=
    hL.mono fun c hc => by
      rcases hc with hc | hc
      · exact hMI.1.1 c hc
      · exact .ofKey (.inl hc)
  obtain ⟨u, hTs⟩ := hty.regular
  exact ⟨e', T', hd, hp, hty, halt, hm g W T Δ' L hX hT hO hLq hps hu hlev Γ ρ Ξ φ sub
    hfr0 T' hRepT ⟨_, hTs⟩⟩

private theorem writtenRootMeaning {Δ : Ctx} {d : Nat} {en : nbe.Engine} {G : Ghost} {e w : U32}
    (h : ∀ W T, WorldExtends (engineWorld en) W → LocalTable.Grows G.locals T →
      WrittenMeaning W T Δ d CEnv.empty e w) :
    ∀ g, InferMotive g en G Δ d e w := by
  intro g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr hlocOK hEnv hav
  refine h W T hX hT g Δ' L hO (hL.of_sub ?_) hps hu hlev Γ ρ Ξ φ sub hfr hlocOK
    CEnv.Below.root rfl (cenvRepOn_empty_of_avoids hEnv hav)
  rintro c (hc | hc | hc)
  · exact .inr hc
  · exact (CEnvNames.empty_cells hc).elim
  · exact .inl hc

private theorem writtenLamMeaning {W : Layered.Nbe.World} {T : LocalTable} {Δ : Ctx}
    {k : Nat} {σ : CEnv} {e w dom body nm bt : U32} {info : U8} {dt d : CVal} {u : Lvl}
    (hus : Δ.unsafe_ = false) (hnd : W.node e = some (.Lam dom body nm info))
    (hpi : W.node w = some (.Pi dom bt nm info))
    (inf : Replays W T Δ (.infer .full σ dom dt))
    (sort : Replays W T Δ (.whnf dt (.sort u))) (ev : Replays W T Δ (.eval σ dom d))
    (ih : WrittenMeaning W T Δ (k + 1) (σ.push (.rigidVar k d)) body bt) :
    WrittenMeaning W T Δ k σ e w := by
  intro g Δ' L hO hL hps hLu hlev len n Γ ρ Ξ φ sub hfr hloc hσB hσid hσ
  have hu := hO.2.2.2.1.trans hus
  have hps' := hps.trans hO.2.1.symm
  have ihDomInf : MotiveInferFull W g Δ' σ dom dt := derives_sound hL.knownMatch (inf Δ' hO)
  have ihDomW := derives_sound hL.knownMatch (sort Δ' hO)
  have ihDomEv := derives_sound hL.knownMatch (ev Δ' hO)
  have hfr0 := hfr
  obtain ⟨hΓ, hctx, hsubEq, hfm, -, hρ, -⟩ := hfr
  have hLDomInf : WorldAgreesC W g (Form.inputNames W Δ' (.infer .full σ dom dt)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hLDomW : WorldAgreesC W g (Form.inputNames W Δ' (.whnf dt (.sort u))) L :=
    hLDomInf.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact ihDomInf.1.1 c hc)
  have hLBody : WorldAgreesC W g (fun c => CCtxNames W.node Δ' c ∨
      CEnvNames W.node (σ.push (.rigidVar k d)) c ∨ CTermNames W.node body c) L := by
    refine hL.mono ?_
    rintro c (hc | hc | hc)
    · exact .ofKey (.inl hc)
    · rcases CEnvNames.of_push hc with hv | hs
      · cases hv with
        | neuHead hh =>
          cases hh with
          | rigid hr =>
            refine (ihDomEv.1 c hr).of_sub ?_
            rintro y (hy | hy | hy)
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.lamDom hnd hy))
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hs))
    · exact .ofKey (.inr (.inr (.lamBody hnd hc)))
  have avoid : ∀ i, Avoids W e i → Avoids W dom i ∧ Avoids W body (i + 1) := by
    intro i h
    cases h <;> grind
  have hσD : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i) :=
    hσ.mono (fun i hi hav => hi (avoid i hav).1)
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, _⟩ :=
    ihDomInf.2 hu L hLDomInf hps' hLu k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
  have ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, S', hSRep, hdtSEq⟩ :=
    ihDomW.2 L hLDomW k Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hSRep with
  | @sort _ uD _ =>
    have hdSort : L.E[Γ] ⊢ d'.subst sub : .sort uD := Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) hdTy
    have hdSort_instL : L.E[Γ] ⊢ Expr.subst sub (d'{Level.param (ℓ := L.ps.length)}) : .sort uD := by
      simpa using hdSort
    obtain ⟨hdB, D', hDRep, hDEq_raw⟩ :=
      ihDomEv.2 L hLDomInf k Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt
        ⟨.sort uD, hdSort_instL⟩
    have hDEq : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort uD := by
      simpa using hDEq_raw (.sort uD) hdSort_instL
    let Γ' := Γ.snoc D'
    have hfr' := hfr0.snoc hDEq.symm
    have hσBody : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W body (i + 1)) :=
      hσ.mono (fun i hi hav => hi (avoid i hav).2)
    have hσ'B : (σ.push (.rigidVar k d)).Below (k + 1) :=
      (Physical.CEnv.Below.mono (Nat.le_succ k) hσB).push
        (.neutral (.rigid (by omega) (Physical.CVal.Below.mono (Nat.le_succ k) hdB)) (fun _ h => nomatch h))
    obtain ⟨b', B₀, hbDen, hbpt, hbTy, _, readback⟩ :=
      ih g Δ' L hO hLBody hps hLu (TermLevelsIn.pi_inv hpi hlev).2 Γ' (ρ.extendRigid k)
        (Ξ.snocVar d') (liftFree φ) sub.lift hfr' hloc.extendRigid hσ'B hσid
        (CEnvRepOn.wk_snoc_rigid hfr'.1 hσB hdB hDRep hσBody)
    have ⟨uB, hB₀Sort⟩ := hbTy.regular
    have hbTy_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : B₀ :=
      Defeq.snocConv hDEq.symm hbTy
    have hB₀Sort_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ B₀ : .sort uB :=
      Defeq.snocConv hDEq.symm hB₀Sort
    have hlamTyped_d' : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE (d'.subst sub) B₀ :=
      Defeq.lamDF hdSort hB₀Sort_d' hB₀Sort_d' hbTy_d' hbTy_d'
    have hPiEq : L.E[Γ] ⊢ .forallE (d'.subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
      Defeq.forallEDF hDEq hB₀Sort_d' hB₀Sort
    have hlamTyped : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE D' B₀ :=
      Defeq.defeqDF hPiEq hlamTyped_d'
    refine ⟨.lam d' b', .forallE D' B₀, .lam (hL.nodesAgree e _ hnd) hdDen hbDen,
      .lam (hL.nodesAgree e _ hnd) hdpt hbpt, hlamTyped, ?_, ?_⟩
    case refine_2 =>
      exact readsBack_pi hΓ hctx hsubEq (hL.nodesAgree w _ hpi) hDEq.right hdDen hdpt hDEq.symm
        (readsBackType_of_readsBack readback (fun _ h => h))
    exact fun _ h => exprDenotes_unique_defeq hΓ hctx hsubEq
      (.lam (hL.nodesAgree e _ hnd) hdDen hbDen) h hlamTyped

/-- Substitution can add universe references from the substituted value.
Every universe reference in the original body is still present. -/
private theorem rawLevels_before_subst {W : Layered.Nbe.World} {ps : List U32}
    {r : RawTerm} (args : List RawTerm) (d : Nat)
    (h : RawTerm.LevelsOK (fun l => W.LevelUsesOnly l ps) (r.substBlock args d)) : RawTerm.LevelsOK (fun l => W.LevelUsesOnly l ps) r := by
  induction r generalizing d <;> simp only [RawTerm.substBlock, RawTerm.LevelsOK] at * <;> grind

private theorem rawLevels_iff {W : Layered.Nbe.World} {ps : List U32}
    {en : nbe.Engine} {e : U32} {r : RawTerm}
    (ext : WorldExtends (engineWorld en) W) (read : RawTermDenotes (termCell en.t.scope) e r) :
    TermLevelsIn W ps e ↔ RawTerm.LevelsOK (fun l => W.LevelUsesOnly l ps) r := by
  have cell : ∀ {i : U32} {a}, termCell en.t.scope i.val = some a → W.node i = some a :=
    fun {i a} h => ext.node i a h
  induction read with
  | bound h => exact ⟨fun _ => trivial, fun _ => .bound (cell h)⟩
  | free h => exact ⟨fun _ => trivial, fun _ => .free (cell h)⟩
  | natLit h => exact ⟨fun _ => trivial, fun _ => .natLit (cell h)⟩
  | strLit h => exact ⟨fun _ => trivial, fun _ => .strLit (cell h)⟩
  | byteArrayLit h => exact ⟨fun _ => trivial, fun _ => .byteArrayLit (cell h)⟩
  | sort h =>
    refine ⟨fun hl => ?_, fun hl => .sort (cell h) hl⟩
    have := cell h
    cases hl <;> grind [RawTerm.LevelsOK]
  | const h =>
    refine ⟨fun hl => ?_, fun hl => .const (cell h) hl⟩
    have := cell h
    cases hl <;> grind [RawTerm.LevelsOK]
  | app h _ _ ia ib =>
    have c := cell h
    exact ⟨fun hl => by cases hl <;> grind [RawTerm.LevelsOK], fun hl => .app c (ia.mpr hl.1) (ib.mpr hl.2)⟩
  | lam h _ _ ia ib =>
    have c := cell h
    exact ⟨fun hl => by cases hl <;> grind [RawTerm.LevelsOK], fun hl => .lam c (ia.mpr hl.1) (ib.mpr hl.2)⟩
  | pi h _ _ ia ib =>
    have c := cell h
    exact ⟨fun hl => by cases hl <;> grind [RawTerm.LevelsOK], fun hl => .pi c (ia.mpr hl.1) (ib.mpr hl.2)⟩
  | letE h _ _ _ it iv ib =>
    have c := cell h
    exact ⟨fun hl => by cases hl <;> grind [RawTerm.LevelsOK],
      fun hl => .letE c (it.mpr hl.1) (iv.mpr hl.2.1) (ib.mpr hl.2.2)⟩
  | proj h _ ih =>
    have c := cell h
    exact ⟨fun hl => by cases hl <;> grind [RawTerm.LevelsOK], fun hl => .proj c (ih.mpr hl)⟩

private theorem writtenBodyLevels {W : Layered.Nbe.World} {ps : List U32}
    {w ty v bt nm : U32} {nd : Bool}
    (hlev : TermLevelsIn W ps w)
    (sel : W.node w = some (.Let ty v bt nm nd) ∨
       ∃ out : nbe.Engine, WorldExtends (engineWorld out) W ∧
         ∃ rb rv, RawTermDenotes (termCell out.t.scope) bt rb ∧ RawTermDenotes (termCell out.t.scope) v rv ∧
           RawTermDenotes (termCell out.t.scope) w (rb.substOne rv 0)) :
    TermLevelsIn W ps bt := by
  rcases sel with cell | ⟨_, ext, rb, rv, hb, _, hw⟩
  · cases hlev <;> grind
  · exact (rawLevels_iff ext hb).mpr (rawLevels_before_subst [rv] 0 ((rawLevels_iff ext hw).mp hlev))

private theorem writtenRaw {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {en : nbe.Engine} {e : U32} {r : RawTerm}
    (hL : WorldAgreesC W g K L) (ext : WorldExtends (engineWorld en) W)
    (hr : RawTermDenotes (termCell en.t.scope) e r) : RawTermDenotes L.nodes e r := by
  have he : ∀ {i : U32} {x}, termCell en.t.scope i.val = some x → L.nodes i.val = some x :=
    fun {i x} h => hL.nodesAgree i x (ext.node i x h)
  induction hr with
  | bound hn => exact .bound (he hn)
  | free hn => exact .free (he hn)
  | sort hn => exact .sort (he hn)
  | const hn => exact .const (he hn)
  | app hn _ _ ihf iha => exact .app (he hn) ihf iha
  | lam hn _ _ iht ihb => exact .lam (he hn) iht ihb
  | pi hn _ _ iht ihb => exact .pi (he hn) iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE (he hn) iht ihv ihb
  | proj hn _ ihs => exact .proj (he hn) ihs
  | natLit hn => exact .natLit (he hn)
  | strLit hn => exact .strLit (he hn)
  | byteArrayLit hn => exact .byteArrayLit (he hn)

private theorem writtenLetRead {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {w t v bt nm : U32} {nd : Bool} {t' v' : Expr L.ζ L.ps.length k}
    {B : Expr L.ζ L.ps.length (k + 1)} {T : Expr L.ζ L.ps.length n} {u uB : Level L.ps.length}
    (hL : WorldAgreesC W g K L)
    (sel : W.node w = some (.Let t v bt nm nd) ∨
       ∃ out : nbe.Engine, WorldExtends (engineWorld out) W ∧
         ∃ rb rv, RawTermDenotes (termCell out.t.scope) bt rb ∧ RawTermDenotes (termCell out.t.scope) v rv ∧
           RawTermDenotes (termCell out.t.scope) w (rb.substOne rv 0))
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    (ht : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ t t')
    (hpt : ExprProjTeleOK L.E L.B L.nodes t t')
    (hv : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v')
    (hpv : ExprProjTeleOK L.E L.B L.nodes v v')
    (hb : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (Ξ.snocLet t' v') (liftFree φ) bt B)
    (hpb : ExprProjTeleOK L.E L.B L.nodes bt B)
    (htTy : L.E[Γ] ⊢ t'.subst sub : .sort u) (hvTy : L.E[Γ] ⊢ v'.subst sub : t'.subst sub)
    (eq : L.E[Γ] ⊢ T ≡ (B.subst sub.lift).inst (v'.subst sub) : .sort uB) :
    ReadsBack L Γ Ξ φ sub w T := by
  rcases sel with cell | ⟨_, ext, rb, rv, rbt, rvv, rw⟩
  · have c := hL.nodesAgree w _ cell
    obtain ⟨_, hs⟩ := eq.right.regular
    have hz := Defeq.zeta htTy hvTy hs eq.right
    exact readsBack_of_eq hΓ hctx hsub (.letE c ht hv hb) (.letE c hpt hpv hpb)
      fun _ h => Defeq.retype L.hE hΓ (eq.trans hz.symm) h
  · rw [← Expr.inst_subst] at eq
    obtain ⟨hd, hp⟩ := query_subst_read hΓ hctx hsub hv hpv hb hpb
      (writtenRaw hL ext rvv) (writtenRaw hL ext rbt) (writtenRaw hL ext rw) eq.right
    exact readsBack_of_eq hΓ hctx hsub hd hp fun _ h => Defeq.retype L.hE hΓ eq h

private theorem writtenLetFrame {W : Layered.Nbe.World} {L : LogicalWorld} {Δ' : Ctx} {d k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {t' v' : Expr L.ζ L.ps.length k} {x' : Expr L.ζ L.ps.length n}
    (hfr : QuoteFrame W L Δ' d Γ ρ Ξ φ sub)
    (hs : SubstEquiv L.E Γ (sub.extend x') (Ξ.snocLet t' v').letSubst) :
    QuoteFrame W L Δ' (d + 1) Γ ρ (Ξ.snocLet t' v') (liftFree φ) (sub.extend x') := by
  obtain ⟨hΓ, hctx, _, hfm, hl, hr, hdk, slots⟩ := hfr
  refine ⟨hΓ, hctx, hs, FreeMapAgrees.extend x' hfm, hl, hr.mono (Nat.le_succ d), by omega,
    fun j x _ hx => ?_⟩
  have hj : j < d := hr j (by rw [hx]; simp)
  have he : (⟨k + 1 - (d + 1) + j, by omega⟩ : Var (k + 1)) = Fin.castSucc ⟨k - d + j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_castSucc]; omega)
  rw [he, Subst.extend_castSucc, slots j x hj hx]

private theorem writtenLetMeaning {W : Layered.Nbe.World} {T : LocalTable} {Δ : Ctx}
    {dep : Nat} {σ : CEnv} {e w t v b nm bt : U32} {nd : Bool} {tt vt tv X : CVal} {u : Lvl}
    (hus : Δ.unsafe_ = false) (hnd : W.node e = some (.Let t v b nm nd))
    (infT : Replays W T Δ (.infer .full σ t tt)) (wh : Replays W T Δ (.whnf tt (.sort u)))
    (infV : Replays W T Δ (.infer .full σ v vt)) (evT : Replays W T Δ (.eval σ t tv))
    (conv : ConvReplays W T Δ tv vt)
    (step : if nd then X = .rigidVar dep tv
       else ∃ a, X = .neutral (.letVal a tv) List.nil ∧ Replays W T Δ (.eval σ v a))
    (ih : WrittenMeaning W T Δ (dep + 1) (σ.push X) b bt)
    (sel : W.node w = some (.Let t v bt nm nd) ∨
       ∃ out : nbe.Engine, WorldExtends (engineWorld out) W ∧
         ∃ rb rv, RawTermDenotes (termCell out.t.scope) bt rb ∧ RawTermDenotes (termCell out.t.scope) v rv ∧
           RawTermDenotes (termCell out.t.scope) w (rb.substOne rv 0)) :
    WrittenMeaning W T Δ dep σ e w := by
  intro g Δ₀ L hO hL hps₀ hLu hlev k n Γ ρ Ξ φ sub hfr hloc hσB hσid hσ
  have hu := hO.2.2.2.1.trans hus
  have hps := hps₀.trans hO.2.1.symm
  have ihT : MotiveInferFull W g Δ₀ σ t tt := derives_sound hL.knownMatch (infT Δ₀ hO)
  have ihTW := derives_sound hL.knownMatch (wh Δ₀ hO)
  have ihV : MotiveInferFull W g Δ₀ σ v vt := derives_sound hL.knownMatch (infV Δ₀ hO)
  have ihEvT := derives_sound hL.knownMatch (evT Δ₀ hO)
  have hfr0 := hfr
  obtain ⟨hΓ, hctx, hsubEq, hfm, _, hρ, _⟩ := hfr
  have avoid : ∀ i, Avoids W e i → Avoids W t i ∧ Avoids W v i ∧ Avoids W b (i + 1) := by
    intro i h
    cases h <;> grind
  have levels := writtenBodyLevels hlev sel

  have hLnd := hL.nodesAgree e _ hnd
  have hLT := hL.of_sub (K₁ := Form.inputNames W Δ₀ (.infer .full σ t tt)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hfootTt : ∀ c, CValNames W.node tt c →
      CFootprint W g (fun y => CCtxNames W.node Δ₀ y ∨ CEnvNames W.node σ y ∨ CTermNames W.node e y) c := fun c hc =>
    (ihT.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hLTW := hL.mono (K₁ := Form.inputNames W Δ₀ (.whnf tt (.sort u))) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootTt y hy)
  have hLV := hL.of_sub (K₁ := Form.inputNames W Δ₀ (.infer .full σ v vt)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
  have hfootVt : ∀ c, CValNames W.node vt c →
      CFootprint W g (fun y => CCtxNames W.node Δ₀ y ∨ CEnvNames W.node σ y ∨ CTermNames W.node e y) c := fun c hc =>
    (ihV.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
  have hLEvT := hL.of_sub (K₁ := Form.inputNames W Δ₀ (.eval σ t tv)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hfootTv : ∀ c, CValNames W.node tv c →
      CFootprint W g (fun y => CCtxNames W.node Δ₀ y ∨ CEnvNames W.node σ y ∨ CTermNames W.node e y) c := fun c hc =>
    (ihEvT.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hσT : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W t i) :=
    hσ.mono (fun _ hi hav => hi ((avoid _ hav).1))
  have hσV : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W v i) :=
    hσ.mono (fun _ hi hav => hi ((avoid _ hav).2.1))
  obtain ⟨httB, t', tt', htDen, htpt, httRep, htTy, _⟩ :=
    ihT.2 hu L hLT hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσT
  obtain ⟨uTt, httSort⟩ := htTy.regular
  obtain ⟨_, su', hsuRep, htW⟩ := ihTW.2 L hLTW dep Γ ρ tt' hΓ hρ hloc.2 httB httRep ⟨.sort uTt, httSort⟩
  cases hsuRep with
  | @sort _ u' _ =>
    have htSort : L.E[Γ] ⊢ t'.subst sub : .sort u' := Defeq.defeqDF (htW (.sort uTt) httSort) htTy
    have htSort_instL : L.E[Γ] ⊢ (t'{Level.param (ℓ := L.ps.length)}).subst sub : .sort u' := by simpa using htSort
    obtain ⟨htvB, tv', htvRep, htvEq⟩ :=
      ihEvT.2 L hLEvT dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub t' hΓ hρ hloc.2 hσB hfm.1 hσT htDen htpt ⟨.sort u', htSort_instL⟩
    have htvEq' : L.E[Γ] ⊢ t'.subst sub ≡ tv' : .sort u' := by simpa using htvEq (.sort u') htSort_instL
    obtain ⟨hvtB, v', vt', hvDen, hvpt, hvtRep, hvTy, _⟩ :=
      ihV.2 hu L hLV hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσV
    obtain ⟨uVt, hvtSort⟩ := hvTy.regular
    have htvVtEq : L.E[Γ] ⊢ tv' ≡ vt' : .sort u' := by
      rcases conv Δ₀ hO with hdir | hdir
      · have ihC1 := derives_sound hL.knownMatch hdir
        have hLC := hL.mono (K₁ := Form.inputNames W Δ₀ (.conv tv vt)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootTv y hy; exact hfootVt y hy)
        exact ihC1 L hLC dep Γ ρ tv' vt' (.sort u') (.sort uVt) hΓ hρ hloc.2 htvB hvtB htvRep hvtRep htvEq'.right hvtSort
      · have ihC2 := derives_sound hL.knownMatch hdir
        have hLC := hL.mono (K₁ := Form.inputNames W Δ₀ (.conv vt tv)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootVt y hy; exact hfootTv y hy)
        have hsym := ihC2 L hLC dep Γ ρ vt' tv' (.sort uVt) (.sort u') hΓ hρ hloc.2 hvtB htvB hvtRep htvRep hvtSort htvEq'.right
        exact Defeq.retype L.hE hΓ hsym.symm htvEq'.right
    have hvTyT : L.E[Γ] ⊢ v'.subst sub : t'.subst sub := Defeq.defeqDF (htvEq'.trans htvVtEq).symm hvTy
    have hσB' : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W b (i + 1)) :=
      hσ.mono (fun _ hi hav => hi ((avoid _ hav).2.2))
    split at step
    · subst X
      have hLB : WorldAgreesC W g (fun y => CCtxNames W.node Δ₀ y ∨
          CEnvNames W.node (σ.push (.rigidVar dep tv)) y ∨ CTermNames W.node b y) L := by
        refine hL.mono ?_
        rintro c (hc | hc | hc)
        · exact .ofKey (.inl hc)
        · rcases CEnvNames.of_push hc with hv | hs
          · cases hv with
            | neuHead hh => cases hh with | rigid hr => exact hfootTv c hr
            | neuSpine hm _ => cases hm
          · exact .ofKey (.inr (.inl hs))
        · exact .ofKey (.inr (.inr (.letBody hnd hc)))
      have hfr' := hfr0.snoc htvEq'.symm
      obtain ⟨b', B, hbDen, hbpt, hbTy, _, B', hdB, hpB, heB, _⟩ :=
        ih g Δ₀ L hO hLB hps₀ hLu levels (Γ.snoc tv') (ρ.extendRigid dep) (Ξ.snocVar t')
          (liftFree φ) sub.lift hfr' hloc.extendRigid
          ((hσB.mono (Nat.le_succ dep)).push (Physical.CVal.Below.rigidVar htvB)) hσid
          (CEnvRepOn.wk_snoc_rigid hfr'.1 hσB htvB htvRep hσB')
      obtain ⟨hd, ht⟩ := have_body_typed hΓ hctx hsubEq htSort hvTyT hbDen
        (Defeq.snocConv htvEq'.symm hbTy)
      have den := ExprDenotes.letE hLnd htDen hvDen hd
      obtain ⟨uB, hB⟩ := hbTy.regular
      have hEq := Defeq.snocConv htvEq'.symm (heB (.sort uB) hB)
      obtain ⟨hdB', _⟩ := have_body_typed hΓ hctx hsubEq htSort hvTyT hdB hEq.right
      exact ⟨.letE t' v' b', _, den, .letE hLnd htpt hvpt hbpt, ht,
        fun _ h => exprDenotes_unique_defeq hΓ hctx hsubEq den h ht,
        writtenLetRead hL sel hΓ hctx hsubEq htDen htpt hvDen hvpt hdB' hpB htSort hvTyT
          (Defeq.inst_congr₂ hEq hvTyT)⟩
    · obtain ⟨x, rfl, ev⟩ := step
      have ihEvV := derives_sound hL.knownMatch (ev Δ₀ hO)
      have hLEvV := hL.of_sub (K₁ := Form.inputNames W Δ₀ (.eval σ v x)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
      have hLB : WorldAgreesC W g (fun y => CCtxNames W.node Δ₀ y ∨
          CEnvNames W.node (σ.push (.neutral (.letVal x tv) List.nil)) y ∨
          CTermNames W.node b y) L := by
        refine hL.mono ?_
        rintro y (hy | hy | hy)
        · exact .ofKey (.inl hy)
        · rcases CEnvNames.of_push hy with hy | hy
          · cases hy with
            | neuHead hh =>
              cases hh with
              | letVal hv =>
                exact (ihEvV.1 y hv).of_sub (fun z hz => by
                  rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
              | letTy ht => exact hfootTv y ht
            | neuSpine hm _ => cases hm
          · exact .ofKey (.inr (.inl hy))
        · exact .ofKey (.inr (.inr (.letBody hnd hy)))
      have hvTyT_instL : L.E[Γ] ⊢ (v'{Level.param (ℓ := L.ps.length)}).subst sub : t'.subst sub := by simpa using hvTyT
      obtain ⟨hxB, x', hxRep, hxEq⟩ :=
        ihEvV.2 L hLEvV dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub v' hΓ hρ hloc.2 hσB hfm.1 hσV hvDen hvpt ⟨_, hvTyT_instL⟩
      have hxEq' : L.E[Γ] ⊢ v'.subst sub ≡ x' : t'.subst sub := by simpa using hxEq _ hvTyT_instL
      have hboundRep : RepC W L Γ ρ (.neutral (.letVal x tv) List.nil) x' := by
        have hxTv : L.E[Γ] ⊢ x' : tv' := Defeq.defeqDF htvEq' hxEq'.right
        simpa [applyArgs] using RepC.neutral (args' := List.nil) (.letVal hxRep htvRep hxTv) rfl
          (fun i hi => by cases hi)
      have hboundB : (CVal.neutral (.letVal x tv) List.nil).Below dep :=
        .neutral (.letVal hxB htvB) (fun _ hm => by cases hm)
      have hpushRep := hσB'.push (sup := fun i => ¬ Avoids W b i) hboundRep ⟨_, hxEq'.right⟩
      have hvXi := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hvTyT
      have hsubEq' : SubstEquiv L.E Γ (sub.extend x') (Ξ.snocLet t' v').letSubst :=
        substEquiv_extend hsubEq (hxEq'.symm.trans hvXi)
      obtain ⟨b', T', hbDen, hbpt, hbTy, _, B, hdB, hpB, heB, _⟩ :=
        ih g Δ₀ L hO hLB hps₀ hLu levels Γ ρ (Ξ.snocLet t' v') (liftFree φ) (sub.extend x')
          (writtenLetFrame hfr0 hsubEq') hloc ((hσB.push hboundB).mono (Nat.le_succ dep)) hσid hpushRep
      have hsame : SubstEquiv L.E Γ (sub.extend x') (sub.extend (v'.subst sub)) :=
        substEquiv_extend (fun _ => .inl rfl) hxEq'.symm
      have hbInstEq := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsame hbTy
      have hbInst : L.E[Γ] ⊢ (b'.subst sub.lift).inst (v'.subst sub) : T' := by
        simpa [Expr.subst_lift_inst] using hbInstEq.right
      obtain ⟨uT, hTSort⟩ := hbInst.regular
      have hletTy : L.E[Γ] ⊢ .letE (t'.subst sub) (v'.subst sub) (b'.subst sub.lift) : T' :=
        (Defeq.zeta htSort hvTyT hTSort hbInst).left
      have den := ExprDenotes.letE hLnd htDen hvDen hbDen
      have hEq := heB (.sort uT) hTSort
      have heq' := hEq.trans (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsame hEq.right)
      rw [← Expr.subst_lift_inst] at heq'
      exact ⟨.letE t' v' b', _, den, .letE hLnd htpt hvpt hbpt, hletTy,
        fun _ h => exprDenotes_unique_defeq hΓ hctx hsubEq den h hletTy,
        writtenLetRead hL sel hΓ hctx hsubEq htDen htpt hvDen hvpt hdB hpB htSort hvTyT heq'⟩

private theorem WrittenEvidenceP.meaning {W : Layered.Nbe.World} {T : LocalTable} {Δ : Ctx}
    {d : Nat} {σ : CEnv} {e w : U32} (ev : WrittenEvidenceP W T Δ d σ e w)
    (hus : Δ.unsafe_ = false) : WrittenMeaning W T Δ d σ e w := by
  induction ev with
  | leaf replay ext grows quote => exact writtenLeafMeaning hus replay ext grows quote
  | lam h1 h2 inf wh ev _ ih => exact writtenLamMeaning hus h1 h2 inf wh ev ih
  | letE cell infT wh infV evT conv step _ sel ih =>
    exact writtenLetMeaning hus cell infT wh infV evT conv step ih sel

/-- An accepted written query reads back its type and has no loose indices. -/
theorem infer_query_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en out : nbe.Engine} {e w : U32} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK en.t) (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hus : Δ.unsafe_ = false) (hd : en.d = 0#u32) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.infer_query en e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_query en e).entry q = .ok ((.Ok w, out), rest)) :
    ∃ G', QuotePost .full rows G Δ en out G' ∧ out.locals = en.locals ∧
      w.val < termLen out.t.scope ∧ (∀ i, Avoids (engineWorld en) e i) ∧
      ∀ g, InferMotive g out G' Δ en.d.val e w := by
  obtain ⟨G', post, locals, bound, avoids, ev⟩ := infer_query_evidenceP flat hinv ho hd he legal h
  exact ⟨G', post.toQuotePost, locals, bound, avoids,
    writtenRootMeaning fun W T hX hT => (ev W T hX hT).meaning hus⟩

/-- Accepting (`true`) Twin run of `check.Checker.defeq` evaluates both terms and converts their values. -/
theorem checker_defeq_trueP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {a b : U32} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ ck.en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q = .ok ((.Ok true, ck'), rest)) :
    ∃ G' va vb, EnginePost W G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      Replays W G'.locals Δ (.eval CEnv.empty a va) ∧ Replays W G'.locals Δ (.eval CEnv.empty b vb) ∧
      ConvReplays W G'.locals Δ va vb := by
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at h
  obtain ⟨⟨r0, en1⟩, mid1, h0, h⟩ := body_bind_ok h
  obtain ⟨_, cut1⟩ := body_prefix _ _ h0
  have legal1 := allReplies_suffix (cut1 ▸ legal)
  cases r0 with
  | Err _ =>
    obtain ⟨fin, _⟩ := body_lift_ok h
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  | Ok va =>
    obtain ⟨G1, a1, hp1, hr1, hb1, ha1, hev1⟩ := eval_term_okP W hinv legal h0
    obtain ⟨⟨r1, en2⟩, mid2, h1, h⟩ := body_bind_ok h
    obtain ⟨_, cut2⟩ := body_prefix _ _ h1
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    cases r1 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok h
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok vb =>
      obtain ⟨G2, b2, hp2, hr2, hb2, ha2, hev2⟩ := eval_term_okP W hp1.inv legal1 h1
      obtain ⟨⟨r2, en3⟩, mid3, h2, h⟩ := body_bind_ok h
      obtain ⟨fin, _⟩ := body_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨G3, hp3, hconv⟩ := types_agree_trueP W hp2.inv (hr1.mono hp2.ext) hr2 (hb1 _) (hb2 _)
        (by rw [hp2.ghost.valOrigin hr1]; exact ha1) ha2 legal2 h2
      have hp23 := hp2.trans hp3
      exact ⟨G3, a1, b2, (hp1.trans hp2).trans hp3, rfl,
        hev1.mono (WorldExtends.refl _) hp23.ghost.locals, hev2.mono (WorldExtends.refl _) hp3.ghost.locals,
        hconv⟩

end Layered.Stateful
