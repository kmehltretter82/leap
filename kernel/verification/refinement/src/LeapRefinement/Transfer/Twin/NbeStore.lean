module

public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Transfers for the `nbe.Store` sources. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning twin run of the default `nbe.Store` is the source's default store. -/
theorem nbe.Store.Insts.CoreDefaultDefault.default_src {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).entry q = ok (r, rest)) :
    nbe.Store.Insts.CoreDefaultDefault.default = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.eq_body] at h
  unfold nbe.Store.Insts.CoreDefaultDefault.default
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `nbe.Store::clear` is the source's cleared store. -/
theorem nbe.Store.clear_src {own : Option InputId} {self : nbe.Store}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).entry q = ok (r, rest)) :
    nbe.Store.clear self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.clear.eq_body] at h
  unfold nbe.Store.clear
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

/-- A generation change drops local values, retaining the native verdicts,
the image used for a fresh pass, and the speculation flag. -/
theorem nbe.Store.reset_keeping_verdicts_src {o : Option InputId} {q rest : Cursor pureSignature}
    {st fresh : nbe.Store} (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts st
      b.eval b.entry q = .ok (fresh, rest)) :
    st.reset_keeping_verdicts = .ok fresh := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts.eq_body] at run
  obtain ⟨⟨native, _⟩, take, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, init, tailRun⟩ := body_bind_ok run
  have defaultSrc := nbe.Store.Insts.CoreDefaultDefault.default_src legal init
  unfold Kernel.nbe.Store.reset_keeping_verdicts
  simp only [take, defaultSrc, bind_ok]
  exact (body_lift_ok tailRun).1

/-- Only an empty pool causes a clone of the image's native verdicts. -/
theorem nbe.Store.pooled_src {o : Option InputId} {q rest : Cursor pureSignature}
    {old : Option nbe.Store} {image : nbe.Store.pooled.closure} {out : nbe.Store}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Store.pooled old image
      b.eval b.entry q = .ok (out, rest)) :
    Kernel.nbe.Store.pooled old image = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Store.pooled.eq_body] at run
  obtain ⟨prior, mid, select, finish⟩ := body_bind_ok run
  unfold Kernel.nbe.Store.pooled
  have source : core.option.Option.unwrap_or_else
      Kernel.nbe.Store.pooled.closure.Insts.CoreOpsFunctionFnOnceTupleStore old image = .ok prior := by
    cases old with
    | some st => exact (body_lift_ok select).1
    | none =>
      rw [Twin.Body.Kernel.nbe.Store.pooled.closure.Insts.CoreOpsFunctionFnOnceTupleStore.call_once.eq_body]
        at select
      obtain ⟨⟨_, _⟩, first, select⟩ := body_bind_lift_ok select
      obtain ⟨_, second, select⟩ := body_bind_lift_ok select
      cases Result.ok_injective (first.symm.trans second)
      obtain ⟨_, clone, select⟩ := body_bind_lift_ok select
      rw [Twin.Body.Kernel.nbe.Store.with_verdicts.eq_body] at select
      obtain ⟨_, _, init, select⟩ := body_bind_ok select
      have defaultSrc := nbe.Store.Insts.CoreDefaultDefault.default_src legal init
      simp only [core.option.Option.unwrap_or_else,
        Kernel.nbe.Store.pooled.closure.Insts.CoreOpsFunctionFnOnceTupleStore.call_once,
        first, clone, Kernel.nbe.Store.with_verdicts, defaultSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact (body_lift_ok select).1
  rw [source, bind_ok]
  exact (body_lift_ok finish).1

/-- A returning store selection agrees with the source under legal replies. -/
theorem nbe.Store.for_context_src {o : Option InputId} {q rest : Cursor pureSignature}
    {st selected : nbe.Store} {ctx : synthetic.Context}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Store.for_context st ctx
      b.eval b.entry q = .ok (selected, rest)) :
    nbe.Store.for_context st ctx = .ok selected := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Store.for_context.eq_body] at run
  obtain ⟨reset, check, run⟩ := body_bind_lift_ok run
  unfold nbe.Store.for_context
  rw [check, bind_ok]
  cases reset with
  | false =>
    replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
    exact (Leap.Host.PureRun.body_lift_ok run).1
  | true =>
    replace run := (body_dite_pos rfl).symm.trans run
    obtain ⟨_, _, resetRun, run⟩ := body_bind_ok run
    have resetSrc := nbe.Store.reset_keeping_verdicts_src legal resetRun
    simp only [↓reduceIte, resetSrc, bind_ok]
    exact (body_lift_ok run).1

end Leap.Host.Transfer
