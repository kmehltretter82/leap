import Layered.Nbe.Physical.WideScan
import Layered.Nbe.Physical.WideTableTwin
import LeapRefinement.Host.Twin.Bodies.L009_1
import LeapRefinement.Host.Twin.Reads.L001_6
import LeapRefinement.Host.Twin.Reads.L002_2
import LeapRefinement.Host.Twin.Reads.L004_3
import LeapRefinement.Host.ReadsCores
import LeapRefinement.Transfer.Twin.NbeViewNode

/-! # Cancellation and coverage during a wide scan -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe

namespace Layered.Nbe.Physical.WidePoll

variable {q mid rest : Cursor pureSignature} {en out : nbe.Engine} {α : Type}

/-- The projections used by the worker and recorded-mode invariants. -/
def fields (en : nbe.Engine) :=
  (en.t, en.env, en.known, en.context, en.params, en.locals, en.packed, en.extra,
    en.s.u, en.s.vals, en.s.locals, en.native, en.wanted, en.aborted, en.probe)

/-- Cancellation has a diagnostic even when the caller entered with a pending abort. -/
def Trace (q rest : Cursor pureSignature) (en out : nbe.Engine) (r : core.result.Result α nbe.Fail) : Prop :=
  fields out = fields en ∧
  match r with
  | .Ok _ => Passed q rest ∧ out.failure = en.failure
  | .Err _ => ∃ err, Stopped q rest out.budget err ∧ out.failure = some (.Error err)

theorem Trace.prepend {next : nbe.Engine} {r : core.result.Result α nbe.Fail}
    (tail : Trace mid rest next out r) (same : fields next = fields en)
    (front : Passed q mid ∧ next.failure = en.failure) : Trace q rest en out r := by
  refine ⟨tail.1.trans same, ?_⟩
  cases r with
  | Ok => exact ⟨front.1.trans tail.2.1, tail.2.2.trans front.2⟩
  | Err =>
    obtain ⟨e, stop, failure⟩ := tail.2
    exact ⟨e, front.1.stop stop, failure⟩

theorem Trace.fail {err : error_ast.Error error.Diagnostic} {f : nbe.Fail}
    (run : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic)
      en err = ok (f, out))
    (stop : Stopped q rest en.budget err) : Trace q rest en out (.Err (T := α) f) := by
  obtain ⟨f, eq, rfl⟩ := fail_engine_eq run
  change core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic err = ok f at eq
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at eq
  cases Result.ok_injective eq
  exact ⟨rfl, err, stop, rfl⟩

def Safe (en out : nbe.Engine) (r : core.result.Result α nbe.Fail)
    (okPost : World → α → Prop) : Prop :=
  ∀ {W G Δ}, Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
    EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
      match r with
      | .Err f => FailureIn W G Δ out f
      | .Ok v => okPost W v

theorem wide_step {r : core.result.Result Bool nbe.Fail}
    (run : let body := Engine.wide_step en
      body.eval body.entry q = ok ((r, out), rest)) :
    Trace q rest en out r ∧ Safe en out r (fun _ _ => True) := by
  dsimp only at run
  rw [Engine.wide_step.eq_body] at run
  obtain ⟨_, borrow, h1⟩ := body_bind_lift_ok run
  cases table : en.s.wide with
  | none =>
    rw [table, core.option.Option.as_mut] at borrow
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, _⟩ := body_bind_lift_ok h1
    simp [core.option.Option.unwrapMut0T0] at unwrap
  | some t =>
    rw [table, core.option.Option.as_mut] at borrow
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, h2⟩ := body_bind_lift_ok h1
    simp only [core.option.Option.unwrapMut0T0] at unwrap
    cases Result.ok_injective unwrap
    obtain ⟨⟨result, next, budget⟩, _, call, h3⟩ := body_bind_ok h2
    obtain ⟨ret, rfl⟩ := body_lift_ok h3
    obtain ⟨trace, valid⟩ := step call
    have post {W G Δ} (inv : Inv W G Δ en) (idle : en.region = none)
        (trial : en.first_trial_env = nbe.NONE) :=
      inv.setSupport (some next) en.s.support en.s.speculative budget
        (valid (table ▸ inv.cache.wide)) (.inr ⟨idle, trial⟩)
    cases result with
    | Ok =>
      cases Result.ok_injective ret
      exact ⟨⟨rfl, trace, rfl⟩, fun inv idle trial => ⟨post inv idle trial, trial, trivial⟩⟩
    | Err =>
      obtain ⟨⟨_, _⟩, failed, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have canceled := Trace.fail (α := Bool) failed trace
      refine ⟨canceled, ?_⟩
      intro W G Δ inv idle trial
      have front := post inv idle trial
      refine ⟨front.trans (.of_fail front.inv failed), ?_, .of_plain (fail_from_diag_plain failed)⟩
      obtain ⟨_, _, rfl⟩ := fail_engine_eq failed
      exact trial


private abbrev WordResult := core.result.Result (Option U64) nbe.Fail
variable {s s' : nbe.wide.Pending} {bits : U64} {r : WordResult}

private def Next (W : World) (root : U32) (s : nbe.wide.Pending) : Option U64 → Prop
  | none => True
  | some word => ScanOK.Cursor W root s word

private def StepSafe (en out : nbe.Engine) (op : nbe.wide.Step) (s s' : nbe.wide.Pending)
    (bits : U64) (r : WordResult) : Prop :=
  ∀ {W G Δ root}, Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
    Pending.Ready s.fromBack → ScanOK W root (op :: Pending.steps s.fromBack) bits.val →
      EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
        match r with
        | .Err f => FailureIn W G Δ out f
        | .Ok word => Next W root s' word

private theorem finish {e : U32} {saved : U64}
    (run : let body := Engine.scan_step en (.Finish e saved) s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Trace q rest en out r ∧ StepSafe en out (.Finish e saved) s s' bits r := by
  dsimp only at run
  rw [Engine.scan_step.eq_body] at run
  obtain ⟨_, borrow, h1⟩ := body_bind_lift_ok run
  cases table : en.s.wide with
  | none =>
    rw [table, core.option.Option.as_mut] at borrow
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, _⟩ := body_bind_lift_ok h1
    simp [core.option.Option.unwrapMut0T0] at unwrap
  | some t =>
    rw [table, core.option.Option.as_mut] at borrow
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, h2⟩ := body_bind_lift_ok h1
    simp only [core.option.Option.unwrapMut0T0] at unwrap
    cases Result.ok_injective unwrap
    obtain ⟨⟨result, next, usage, budget⟩, _, call, h3⟩ := body_bind_ok h2
    obtain ⟨ret, rfl⟩ := body_lift_ok h3
    obtain ⟨trace, valid⟩ := insert call
    have post {W G Δ} (inv : Inv W G Δ en) (idle : en.region = none)
        (trial : en.first_trial_env = nbe.NONE) (cover : WordCovers W e bits.val) :=
      inv.setSupport (some next) usage en.s.speculative budget
        (valid (table ▸ inv.cache.wide) cover) (.inr ⟨idle, trial⟩)
    cases result with
    | Ok stored =>
      cases stored with
      | false =>
        cases Result.ok_injective ret
        refine ⟨⟨rfl, trace, rfl⟩, ?_⟩
        intro W G Δ root inv idle trial ready scan
        exact ⟨post inv idle trial (ScanOK.publish scan).1, trial, trivial⟩
      | true =>
        obtain ⟨_, joined, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective joined
        cases Result.ok_injective ret
        refine ⟨⟨rfl, trace, rfl⟩, ?_⟩
        intro W G Δ root inv idle trial ready scan
        obtain ⟨cover, merged⟩ := ScanOK.publish scan
        exact ⟨post inv idle trial cover, trial, ready, merged⟩
    | Err =>
      obtain ⟨⟨_, _⟩, failed, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have canceled := Trace.fail (α := Option U64) failed trace
      refine ⟨canceled, ?_⟩
      intro W G Δ root inv idle trial ready scan
      have front := post inv idle trial (ScanOK.publish scan).1
      refine ⟨front.trans (.of_fail front.inv failed), ?_, .of_plain (fail_from_diag_plain failed)⟩
      obtain ⟨_, _, rfl⟩ := fail_engine_eq failed
      exact trial

theorem Passed.read {body : Body pureSignature α} {v : α}
    (run : body.eval body.entry q = ok (v, rest))
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll)) : Passed q rest := by
  obtain ⟨pre, eq, safe⟩ := quiet.eval_consumed run
  refine ⟨pre, eq, ?_⟩
  intro x mem a value tok ticket poll
  subst x
  exact False.elim (safe _ mem rfl)

theorem Passed.legal {P : ReplyAt pureSignature → Prop} (h : Passed q rest)
    (legal : AllReplies P q) :
    AllReplies P rest := by
  obtain ⟨_, rfl, _⟩ := h
  exact allReplies_suffix legal

private theorem expand_trace {steps : List nbe.wide.Step} {usage : nbe.wide.Usage}
    (front : Passed q rest)
    (run : ScanOK.pushList (fun st u => ok ((core.result.Result.Ok (some 0#u64) : WordResult),
      { en with s := { en.s with support := u } }, st)) steps s usage = ok (r, out, s')) :
    Trace q rest en out r := by
  induction steps generalizing s usage with
  | nil =>
    rw [ScanOK.pushList] at run
    cases Result.ok_injective run
    exact ⟨rfl, front, rfl⟩
  | cons _ _ ih =>
    rw [ScanOK.pushList] at run
    obtain ⟨⟨_, _⟩, _, more⟩ := bind_eq_ok run
    exact ih more

private theorem visit_trace {e : U32}
    (run : let body := Engine.scan_step en (.Visit e) s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Trace q rest en out r := by
  dsimp only at run
  rw [Engine.scan_step.eq_body] at run
  obtain ⟨_, _, h1⟩ := body_bind_lift_ok run
  obtain ⟨_, _, packed, h2⟩ := body_bind_ok h1
  obtain ⟨mask, _, masks, h3⟩ := body_bind_ok h2
  have front := (Passed.read packed (by reads_within)).trans (Passed.read masks (by reads_within))
  by_cases narrow : (mask != scope_backend.ALL_VARIABLES) = true
  · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos narrow).symm.trans h3)
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨rfl, front, rfl⟩
  obtain ⟨_, _, h4⟩ := body_bind_lift_ok ((body_dite_neg narrow).symm.trans h3)
  obtain ⟨bound, _, h5⟩ := body_bind_lift_ok h4
  by_cases test : bound = true
  · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos test).symm.trans h5)
    iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨rfl, front, rfl⟩
  obtain ⟨_, _, h6⟩ := body_bind_lift_ok ((body_dite_neg test).symm.trans h5)
  obtain ⟨_, _, h7⟩ := body_bind_lift_ok h6
  obtain ⟨found, _, h8⟩ := body_bind_lift_ok h7
  cases found with
  | some =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h8
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨rfl, front, rfl⟩
  | none =>
    obtain ⟨⟨stack, usage⟩, _, h9⟩ := body_bind_lift_ok h8
    obtain ⟨_, _, h10⟩ := body_bind_lift_ok h9
    obtain ⟨nv, _, view, h11⟩ := body_bind_ok h10
    obtain ⟨ret, rfl⟩ := body_lift_ok h11
    exact expand_trace (steps := (ScanOK.children nv).reverse) (s := stack) (usage := usage)
      (front.trans (Passed.read view (by reads_within))) (by cases nv <;> exact ret)

private abbrev ScanArgs := nbe.Engine × nbe.wide.Pending × U64
private abbrev ScanOut := WordResult × nbe.Engine × nbe.wide.Pending

private def Covers (root : U32) (W : World) : Option U64 → Prop
  | none => True
  | some word => WordCovers W root word.val

private def Scanned (P : ReplyAt pureSignature → Prop) (en : nbe.Engine) (s : nbe.wide.Pending)
    (bits : U64) (q : Cursor pureSignature) (result : ScanOut) (rest : Cursor pureSignature) : Prop :=
  let (r, out, _) := result
  Trace q rest en out r ∧
  ∀ {W G Δ root}, AllReplies P q → Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
    ScanOK.Cursor W root s bits →
    EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
      match r with
      | .Err f => FailureIn W G Δ out f
      | .Ok word => Covers root W word

private def Steps (P : ReplyAt pureSignature → Prop) : Prop :=
  ∀ {en s bits op r out s' q rest}, (let body := Engine.scan_step en op s bits
    body.eval body.entry q = ok ((r, out, s'), rest)) →
    Trace q rest en out r ∧ (AllReplies P q → StepSafe en out op s s' bits r)

private theorem scan_loop {P : ReplyAt pureSignature → Prop} (steps : Steps P)
    (run : let body := Engine.scan_word_loop en s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Scanned P en s bits q (r, out, s') rest := by
  dsimp only at run
  rw [Engine.scan_word_loop.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : ScanArgs) start result stop =>
    Scanned P x.1 x.2.1 x.2.2 start result stop)
    _ ?_ () (en, s, bits) q (r, out, s') rest run
  intro _ ⟨entry, stack, mask⟩ calls ih start result stop run
  dsimp only at run
  obtain ⟨⟨op, pending, usage⟩, pop, h1⟩ := bind_lift_ok run
  cases op with
  | none =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h1
    cases Result.ok_injective ret
    refine ⟨⟨rfl, .refl _, rfl⟩, ?_⟩
    intro W G Δ root legal inv idle trial cursor
    exact ⟨ScanOK.support inv usage, trial, (cursor.pop pop).2⟩
  | some op =>
    obtain ⟨⟨paid, next⟩, _, call, h2⟩ := bind_body_ok h1
    obtain ⟨trace, valid⟩ := wide_step call
    cases paid with
    | Err =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h2
      cases Result.ok_injective ret
      refine ⟨⟨trace.1, trace.2⟩, ?_⟩
      intro W G Δ root legal inv idle trial cursor
      have popped := ScanOK.support inv usage
      obtain ⟨post, more⟩ := valid popped.inv idle trial
      exact ⟨popped.trans post, more⟩
    | Ok admitted =>
      by_cases admitted' : admitted = true
      · obtain ⟨⟨answer, after, tail⟩, _, exec, h3⟩ := bind_body_ok ((evalWith_dite_pos admitted').symm.trans h2)
        obtain ⟨advanced, progress⟩ := steps exec
        have first : Trace start _ entry after answer := advanced.prepend trace.1 trace.2
        have frame {W G Δ root} (legal : AllReplies P start) (inv : Inv W G Δ entry)
            (idle : entry.region = none) (trial : entry.first_trial_env = nbe.NONE)
            (cursor : ScanOK.Cursor W root stack mask) := by
          have popped := ScanOK.support inv usage
          obtain ⟨post, trial', _⟩ := valid popped.inv idle trial
          obtain ⟨ready, current⟩ := cursor.pop pop
          obtain ⟨endPost, more⟩ := progress (trace.2.1.legal legal) post.inv
            (post.effect.idle idle) trial' ready current
          exact And.intro ((popped.trans post).trans endPost) more
        cases answer with
        | Err =>
          obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h3
          cases Result.ok_injective ret
          exact ⟨first, fun legal inv idle trial cursor => frame legal inv idle trial cursor⟩
        | Ok word =>
          cases word with
          | none =>
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h3
            cases Result.ok_injective ret
            exact ⟨first, fun legal inv idle trial cursor => frame legal inv idle trial cursor⟩
          | some word =>
            obtain ⟨suffix, finish⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok h3)
            refine ⟨suffix.prepend first.1 first.2, ?_⟩
            intro W G Δ root legal inv idle trial cursor
            obtain ⟨post, trial', cursor'⟩ := frame legal inv idle trial cursor
            obtain ⟨last, more⟩ := finish (first.2.1.legal legal) post.inv (post.effect.idle idle) trial' cursor'
            exact ⟨post.trans last, more⟩
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg admitted').symm.trans h2)
        cases Result.ok_injective ret
        refine ⟨⟨trace.1, trace.2⟩, ?_⟩
        intro W G Δ root legal inv idle trial cursor
        have popped := ScanOK.support inv usage
        obtain ⟨post, more⟩ := valid popped.inv idle trial
        exact ⟨popped.trans post, more⟩

private theorem read_word_of_steps {P : ReplyAt pureSignature → Prop} (steps : Steps P) {root : U32}
    (run : let body := Engine.read_word en root
      body.eval body.entry q = ok ((r, out), rest)) :
    Trace q rest en out r ∧ (AllReplies P q → Safe en out r (Covers root)) := by
  dsimp only at run
  rw [Engine.read_word.eq_body] at run
  obtain ⟨_, borrow, h1⟩ := body_bind_lift_ok run
  cases Result.ok_injective borrow
  obtain ⟨t, unwrap, h2⟩ := body_bind_lift_ok h1
  obtain ⟨found, read, h3⟩ := body_bind_lift_ok h2
  cases found with
  | some mask =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h3
    cases Result.ok_injective ret
    refine ⟨⟨rfl, .refl _, rfl⟩, ?_⟩
    intro legal W G Δ inv idle trial
    have table : en.s.wide = some t := by
      cases eq : en.s.wide <;> simp [eq, core.option.Option.unwrap, Result.ofOption] at unwrap
      exact congrArg some unwrap
    have valid := inv.cache.wide
    rw [table] at valid
    exact ⟨.refl inv, trial, valid.get read⟩
  | none =>
    obtain ⟨stack, init, h4⟩ := body_bind_lift_ok h3
    obtain ⟨⟨result, after, last⟩, _, scanned, h5⟩ := body_bind_ok h4
    obtain ⟨ret, rfl⟩ := body_lift_ok h5
    obtain ⟨usage, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    rw [Engine.scan_word.eq_body] at scanned
    obtain ⟨⟨_, u⟩, push, loop⟩ := body_bind_lift_ok scanned
    obtain ⟨trace, valid⟩ := scan_loop steps loop
    refine ⟨⟨trace.1, ?_⟩, ?_⟩
    · cases r <;> exact trace.2
    intro legal W G Δ inv idle trial
    have empty : stack.fromBack = [] := by
      unfold nbe.wide.Pending.Insts.CoreDefaultDefault.default at init
      obtain ⟨_, new, done⟩ := bind_eq_ok init
      cases Result.ok_injective new
      cases Result.ok_injective done
      rfl
    have start := ScanOK.support inv u
    obtain ⟨post, endTrial, done⟩ := valid legal start.inv idle trial (ScanOK.Cursor.start W empty push)
    have released := ScanOK.support post.inv usage
    refine ⟨(start.trans post).trans released, endTrial, ?_⟩
    cases r with
    | Err => exact FailureIn.post released rfl done
    | Ok => exact done

variable {own : Option InputId} {W : World} {G : Ghost} {Δ : Ctx}

private theorem bind_return {α β : Type} {v : Result α} {x : α} {k : α → Result β} {y : β}
    (value : v = ok x) (next : k x = ok y) : Aeneas.Std.bind v k = ok y := by
  rw [value, bind_ok]
  exact next

theorem visit_src {e : U32}
    (wf : Leap.Refinement.Terms.TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Engine.scan_step en (.Visit e) s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    nbe.Engine.scan_step en (.Visit e) s bits = ok (r, out, s') := by
  dsimp only at run
  rw [Engine.scan_step.eq_body] at run
  obtain ⟨_, view, h1⟩ := body_bind_lift_ok run
  obtain ⟨_, _, packed, h2⟩ := body_bind_ok h1
  obtain ⟨mask, _, masks, h3⟩ := body_bind_ok h2
  unfold nbe.Engine.view at view
  cases Result.ok_injective view
  have front := Passed.read packed (by reads_within)
  have read := Transfer.nbe.View.impl.packed_src wf.packed legal packed
  have maskEq := Transfer.scope_backend.Storage.mask_from_packed_src wf.wide_masks
    (front.legal legal) masks
  simp only [nbe.Engine.scan_step, nbe.Engine.view, bind_ok, read, maskEq]
  by_cases narrow : (mask != scope_backend.ALL_VARIABLES) = true
  · rw [ite_eq_left narrow]
    exact (body_lift_ok ((body_dite_pos narrow).symm.trans h3)).1
  obtain ⟨_, kind, h4⟩ := body_bind_lift_ok ((body_dite_neg narrow).symm.trans h3)
  obtain ⟨bound, eq, h5⟩ := body_bind_lift_ok h4
  rw [ite_eq_right narrow, kind, bind_ok, eq, bind_ok]
  by_cases test : bound = true
  · rw [ite_eq_left test]
    exact (body_lift_ok ((body_dite_pos test).symm.trans h5)).1
  obtain ⟨_, borrow, h6⟩ := body_bind_lift_ok ((body_dite_neg test).symm.trans h5)
  obtain ⟨_, unwrap, h7⟩ := body_bind_lift_ok h6
  obtain ⟨found, get, h8⟩ := body_bind_lift_ok h7
  rw [ite_eq_right test, borrow, bind_ok, unwrap, bind_ok, get, bind_ok]
  cases found with
  | some => exact (body_lift_ok h8).1
  | none =>
    obtain ⟨⟨stack, usage⟩, push, h9⟩ := body_bind_lift_ok h8
    obtain ⟨_, viewEq, h10⟩ := body_bind_lift_ok h9
    unfold nbe.Engine.view at viewEq
    cases Result.ok_injective viewEq
    obtain ⟨nv, _, decoded, h11⟩ := body_bind_ok h10
    have front' := front.trans (Passed.read masks (by reads_within))
    have node := Transfer.nbe.View.view_node_src wf.packed wf.extra
      (front'.legal legal) decoded
    simp only [push, bind_ok]
    refine bind_return node ?_
    exact (body_lift_ok h11).1

private theorem shift {e : U32}
    (run : let body := Engine.scan_step en (.Shift e) s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    Trace q rest en out r ∧
    (AllReplies (LegalReply pureClosures own) q → StepSafe en out (.Shift e) s s' bits r) := by
  dsimp only at run
  rw [Engine.scan_step.eq_body] at run
  obtain ⟨_, view, h1⟩ := body_bind_lift_ok run
  obtain ⟨_, _, packed, h2⟩ := body_bind_ok h1
  obtain ⟨_, _, loose, h3⟩ := body_bind_ok h2
  obtain ⟨ret, rfl⟩ := body_lift_ok h3
  have front := Passed.read packed (by reads_within)
  constructor
  · simp only [lift, bind_ok] at ret
    cases Result.ok_injective ret
    exact ⟨rfl, front.trans (Passed.read loose (by reads_within)), rfl⟩
  intro legal W G Δ root inv idle trial ready scan
  unfold nbe.Engine.view at view
  cases Result.ok_injective view
  have read := Transfer.nbe.View.impl.packed_src inv.world.storeWF.packed legal packed
  have bound := Transfer.scope_backend.Storage.loose_from_packed_src inv.world.storeWF.wide_masks
    (front.legal legal) loose
  have src : nbe.Engine.scan_step en (.Shift e) s bits = ok (r, out, s') := by
    simp only [nbe.Engine.scan_step, nbe.Engine.view, bind_ok, read, bound]
    exact ret
  obtain ⟨post, same, detail⟩ := ScanOK.scan_step inv idle trial ready scan src
  refine ⟨post, same, ?_⟩
  rcases r with (_ | _) | _ <;> exact detail

private theorem steps (own : Option InputId) : Steps (LegalReply pureClosures own) := by
  intro en s bits op r out s' q rest run
  cases op with
  | Shift => exact shift run
  | Finish =>
    obtain ⟨trace, valid⟩ := finish run
    exact ⟨trace, fun _ => valid⟩
  | Visit =>
    refine ⟨visit_trace run, ?_⟩
    intro legal W G Δ root inv idle trial ready scan
    obtain ⟨post, same, detail⟩ := ScanOK.scan_step inv idle trial ready scan (visit_src inv.world.storeWF legal run)
    refine ⟨post, same, ?_⟩
    rcases r with (_ | _) | _ <;> exact detail

theorem scan_fields {op : nbe.wide.Step}
    (run : let body := Engine.scan_step en op s bits
      body.eval body.entry q = ok ((r, out, s'), rest)) :
    fields out = fields en := (steps none run).1.1

theorem read_word (own : Option InputId) {root : U32}
    (run : let body := Engine.read_word en root
      body.eval body.entry q = ok ((r, out), rest)) :
    Trace q rest en out r ∧ (AllReplies (LegalReply pureClosures own) q → Safe en out r (Covers root)) :=
  read_word_of_steps (steps own) run

end Layered.Nbe.Physical.WidePoll
