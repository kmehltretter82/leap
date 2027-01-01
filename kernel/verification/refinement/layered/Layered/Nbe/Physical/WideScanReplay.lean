import Layered.Nbe.Physical.WideTableReplay
import Layered.Nbe.Physical.WideScanTwin

/-! # Replaying the scan with a fixed cancellation token -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim Leap.Refinement.Terms

namespace Layered.Nbe.Physical.WideReplay

variable {q rest : Cursor pureSignature} {en out : nbe.Engine} {own : Option InputId}

abbrev fixed (tok : limits.CancelToken) (en : nbe.Engine) : nbe.Engine :=
  { en with budget := reset tok en.budget }

theorem Replay.legal {P : Prop} {L : ReplyAt pureSignature → Prop} (h : Replay q rest P)
    (legal : AllReplies L q) : AllReplies L rest := by
  obtain ⟨pre, rfl, _⟩ := h
  exact fun x hx => legal x (List.mem_append_right pre hx)

theorem terms {en out : nbe.Engine} (same : WidePoll.fields out = WidePoll.fields en)
    (wf : TermStoreWF en.t.scope) : TermStoreWF out.t.scope := by
  have eq : out.t = en.t := congrArg Prod.fst same
  exact eq ▸ wf

theorem wide_step {r : core.result.Result Bool nbe.Fail}
    (run : let body := Engine.wide_step en
      body.eval body.entry q = ok ((r, out), rest)) :
    Replay q rest (∀ tok, nbe.Engine.wide_step (fixed tok en) = ok (r, fixed tok out)) := by
  dsimp only at run
  rw [Engine.wide_step.eq_body] at run
  obtain ⟨⟨_, _⟩, borrow, h1⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, unwrap, h2⟩ := body_bind_lift_ok h1
  obtain ⟨⟨result, next, budget⟩, _, call, h3⟩ := body_bind_ok h2
  obtain ⟨ret, rfl⟩ := body_lift_ok h3
  rw [wide.WideReads.step.eq_body] at call
  obtain ⟨⟨checked, _⟩, _, poll, done⟩ := body_bind_ok call
  obtain ⟨answer, rfl⟩ := body_lift_ok done
  refine (check poll).map ?_
  rintro ⟨rfl, same⟩ tok
  obtain ⟨⟨_, _⟩, paid, answer⟩ := bind_eq_ok answer
  cases Result.ok_injective answer
  cases Result.ok_injective ret
  simp only [nbe.Engine.wide_step, fixed, borrow, unwrap, nbe.wide.WideReads.step,
    sealed_check, paid, bind_ok, Aeneas.Std.uncurry_apply_pair, same]

private abbrev WordResult := core.result.Result (Option U64) nbe.Fail
variable {s s' : nbe.wide.Pending} {bits : U64} {r : WordResult}

def StepToken : Prop :=
  ∀ tok en op s bits r out s', nbe.Engine.scan_step en op s bits = ok (r, out, s') →
    nbe.Engine.scan_step (fixed tok en) op s bits = ok (r, fixed tok out, s')

theorem failed (en : nbe.Engine) (err : error_ast.Error error.Diagnostic) :
    nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic) en err =
      ok ((), { en with failure := some (.Error err) }) := by
  unfold nbe.Engine.fail
  change Aeneas.Std.bind (.ok (.Error err : nbe.Failure)) _ = _
  rw [bind_ok]

private theorem scan_step {op : nbe.wide.Step} (token : StepToken)
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Engine.scan_step en op s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Replay q rest (∀ tok, nbe.Engine.scan_step (fixed tok en) op s bits = ok (r, fixed tok out, s')) := by
  dsimp only at run
  cases op with
  | Visit =>
    obtain ⟨pre, eq⟩ := body_prefix _ _ run
    exact ⟨pre, eq, fun _ tok => token tok _ _ _ _ _ _ _ (WidePoll.visit_src wf legal run)⟩
  | Shift =>
    obtain ⟨pre, eq⟩ := body_prefix _ _ run
    refine ⟨pre, eq, fun _ tok => token tok _ _ _ _ _ _ _ ?_⟩
    rw [Engine.scan_step.eq_body] at run
    obtain ⟨_, view, h1⟩ := body_bind_lift_ok run
    obtain ⟨_, _, packed, h2⟩ := body_bind_ok h1
    obtain ⟨_, _, loose, h3⟩ := body_bind_ok h2
    unfold nbe.Engine.view at view
    cases Result.ok_injective view
    have read := Transfer.nbe.View.impl.packed_src wf.packed legal packed
    have front := WidePoll.Passed.read packed (by reads_within)
    have bound := Transfer.scope_backend.Storage.loose_from_packed_src wf.wide_masks
      (front.legal legal) loose
    simp only [nbe.Engine.scan_step, nbe.Engine.view, bind_ok, read, bound]
    exact (body_lift_ok h3).1
  | Finish =>
    rw [Engine.scan_step.eq_body] at run
    obtain ⟨⟨_, _⟩, borrow, h1⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, unwrap, h2⟩ := body_bind_lift_ok h1
    obtain ⟨⟨result, next, usage, budget⟩, _, call, h3⟩ := body_bind_ok h2
    obtain ⟨ret, rfl⟩ := body_lift_ok h3
    refine (insert call).map ?_
    intro write tok
    simp only [nbe.Engine.scan_step, fixed, borrow, unwrap, write tok, bind_ok,
      Aeneas.Std.uncurry_apply_pair]
    rcases result with (_ | _) | _
    · cases Result.ok_injective ret; rfl
    · obtain ⟨_, combine, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      rw [combine, bind_ok]
      rfl
    · obtain ⟨⟨_, _⟩, failEq, ret⟩ := bind_eq_ok ret
      rw [failed] at failEq
      cases Result.ok_injective failEq
      cases Result.ok_injective ret
      simp only [failed, bind_ok, Aeneas.Std.uncurry_apply_pair]

private abbrev ScanArgs := nbe.Engine × nbe.wide.Pending × U64
private abbrev ScanOut := WordResult × nbe.Engine × nbe.wide.Pending

private def scanSpec (x : ScanArgs) (result : ScanOut) : Prop :=
  ∀ tok, nbe.Engine.scan_word_loop (fixed tok x.1) x.2.1 x.2.2 =
    ok (result.1, fixed tok result.2.1, result.2.2)

private theorem scan_loop (token : StepToken)
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Engine.scan_word_loop en s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Replay q rest (scanSpec (en, s, bits) (r, out, s')) := by
  dsimp only at run
  rw [Engine.scan_word_loop.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : ScanArgs) start result stop =>
    TermStoreWF x.1.t.scope → AllReplies (LegalReply pureClosures own) start →
      Replay start stop (scanSpec x result)) _ ?_ () (en, s, bits) q (r, out, s') rest run wf legal
  intro _ ⟨entry, stack, mask⟩ calls ih start result stop run well legal
  dsimp only at run well
  obtain ⟨⟨op, pending, usage⟩, pop, h1⟩ := bind_lift_ok run
  cases op with
  | none =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    rw [nbe.Engine.scan_word_loop.eq_def]
    simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair]
  | some op =>
    obtain ⟨⟨paid, next⟩, _, call, h2⟩ := bind_body_ok h1
    have front := wide_step call
    have well' : TermStoreWF next.t.scope := terms (WidePoll.wide_step call).1.1 well
    rcases paid with (_ | _) | _
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg Bool.false_ne_true).symm.trans h2)
      cases Result.ok_injective ret
      refine front.map ?_
      intro eq tok
      rw [nbe.Engine.scan_word_loop.eq_def]
      have debit := eq tok
      simp only [fixed] at debit
      simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair, debit, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨⟨answer, after, tail⟩, _, exec, h3⟩ := bind_body_ok ((evalWith_dite_pos rfl).symm.trans h2)
      have step := scan_step token well' (front.legal legal) exec
      have both := front.join step And.intro
      rcases answer with (_ | bits') | _
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h3
        cases Result.ok_injective ret
        refine both.map ?_
        rintro ⟨debit, take⟩ tok
        rw [nbe.Engine.scan_word_loop.eq_def]
        simp only [fixed] at debit take
        simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair, debit, ↓reduceIte, take]
      · have more := ih () _ _ _ _ (MBody.evalWith_call_ok h3)
          (terms (WidePoll.scan_fields exec) well') (both.legal legal)
        refine both.join more ?_
        rintro ⟨debit, take⟩ go tok
        rw [nbe.Engine.scan_word_loop.eq_def]
        simp only [fixed] at debit take
        simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair, debit, ↓reduceIte, take]
        exact go tok
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h3
        cases Result.ok_injective ret
        refine both.map ?_
        rintro ⟨debit, take⟩ tok
        rw [nbe.Engine.scan_word_loop.eq_def]
        simp only [fixed] at debit take
        simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair, debit, ↓reduceIte, take]
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h2
      cases Result.ok_injective ret
      refine front.map ?_
      intro eq tok
      rw [nbe.Engine.scan_word_loop.eq_def]
      have debit := eq tok
      simp only [fixed] at debit
      simp only [fixed, pop, bind_ok, Aeneas.Std.uncurry_apply_pair, debit]

theorem read_word {root : U32} (token : StepToken)
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Engine.read_word en root
      body.eval body.entry q = ok ((r, out), rest)) :
    Replay q rest (∀ tok, nbe.Engine.read_word (fixed tok en) root = ok (r, fixed tok out)) := by
  dsimp only at run
  rw [Engine.read_word.eq_body] at run
  obtain ⟨_, borrow, h1⟩ := body_bind_lift_ok run
  obtain ⟨_, unwrap, h2⟩ := body_bind_lift_ok h1
  obtain ⟨found, read, h3⟩ := body_bind_lift_ok h2
  cases found with
  | some =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h3
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    simp only [nbe.Engine.read_word, fixed, borrow, unwrap, read, bind_ok]
  | none =>
    obtain ⟨stack, init, h4⟩ := body_bind_lift_ok h3
    obtain ⟨⟨result, after, last⟩, _, scanned, h5⟩ := body_bind_ok h4
    obtain ⟨ret, rfl⟩ := body_lift_ok h5
    obtain ⟨_, release, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    rw [Engine.scan_word.eq_body] at scanned
    obtain ⟨⟨_, u⟩, push, loop⟩ := body_bind_lift_ok scanned
    refine (scan_loop (en := { en with s := { en.s with support := u } }) token wf legal loop).map ?_
    intro eq tok
    have replay := eq tok
    simp only [fixed] at replay
    simp only [nbe.Engine.read_word, fixed, borrow, unwrap, read, bind_ok, init, nbe.Engine.scan_word,
      push, Aeneas.Std.uncurry_apply_pair, replay, release]

end Layered.Nbe.Physical.WideReplay
