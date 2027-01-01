import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L000_3

/-! # Cancellation replies consumed by one run -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Stateful.EvalPollSim

/-- A single pure-host reply is not a `true` cancellation poll. -/
def NoTruePoll (r : ReplyAt pureSignature) : Prop :=
  ∀ tok b tok' tk, r = ⟨.cancelPoll, tok, (b, tok'), tk⟩ → b = false

/-- Every cancellation poll in the consumed cursor `used` answered `false`. -/
abbrev AllFalsePolls (used : Cursor pureSignature) : Prop :=
  AllReplies NoTruePoll used

/-- Some cancellation poll in the consumed cursor `used` answered `true`. -/
def HasTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ tok tok' tk, ⟨.cancelPoll, tok, (true, tok'), tk⟩ ∈ used

theorem allFalsePolls_append {u₁ u₂ : Cursor pureSignature} :
    AllFalsePolls (u₁ ++ u₂) ↔ AllFalsePolls u₁ ∧ AllFalsePolls u₂ := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left u₂ hr),
           fun r hr => h r (List.mem_append_right u₁ hr)⟩
  · rintro ⟨h₁, h₂⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h₁ r hr
    · exact h₂ r hr

theorem allFalsePolls_iff_not_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ↔ ¬ HasTruePoll used := by
  constructor
  · rintro hall ⟨tok, tok', tk, hmem⟩
    have := hall _ hmem tok true tok' tk rfl
    cases this
  · intro hnot r hr tok b tok' tk hreq
    cases b with
    | false => rfl
    | true => exact absurd ⟨tok, tok', tk, hreq ▸ hr⟩ hnot

theorem allFalsePolls_or_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ∨ HasTruePoll used := by
  by_cases h : HasTruePoll used
  · exact .inr h
  · exact .inl ((allFalsePolls_iff_not_hasTruePoll used).mpr h)

/-- The first true cancellation poll in a consumed prefix. The tail contains only the
replies consumed after that poll, so a no-resumption fact can constrain it directly. -/
structure FirstTruePoll (used : Cursor pureSignature) where
  before : Cursor pureSignature
  token : limits.CancelToken
  returnedToken : limits.CancelToken
  ticket : Nat
  after : Cursor pureSignature
  cut : used = before ++ ⟨.cancelPoll, token, (true, returnedToken), ticket⟩ :: after
  beforeFalse : AllFalsePolls before

/-- The consumed prefix has a true cancellation poll and no subsequent cancellation poll. -/
def TerminalTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ poll : FirstTruePoll used, AllReplies (fun r => r.site ≠ PureSite.cancelPoll) poll.after

/-- A false-poll run before a terminating true poll only lengthens the
portion of the trace before that poll. -/
theorem TerminalTruePoll.prepend_false {used pre : Cursor pureSignature}
    (stopped : TerminalTruePoll used) (before : AllFalsePolls pre) :
    TerminalTruePoll (pre ++ used) := by
  obtain ⟨poll, noPoll⟩ := stopped
  refine ⟨⟨pre ++ poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after, ?_,
    allFalsePolls_append.mpr ⟨before, poll.beforeFalse⟩⟩, noPoll⟩
  rw [List.append_assoc]
  exact congrArg (pre ++ ·) poll.cut

/-- The extra poll for work outside the heartbeat counter can replace the token.
Only cancellation changes the reached limit. -/
theorem budget_check_cancel_poll
    {budget budget' : limits.Budget} {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.limits.Budget.check_cancel budget).eval
      (Twin.Body.Kernel.limits.Budget.check_cancel budget).entry q = .ok ((res, budget'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, budget.cancel, (flag, token), ticket⟩ :: rest ∧
      (flag = false → res = .Ok () ∧ budget' = { budget with cancel := token }) ∧
      (flag = true → ∃ err, limits.exceeded .Cancelled = .ok (.Unsupported err) ∧
        res = .Err (.Unsupported err) ∧ budget' = { budget with cancel := token, reached := some .Cancelled }) := by
  rw [Twin.Body.Kernel.limits.Budget.check_cancel.eq_body] at run
  obtain ⟨⟨flag, token⟩, _, read, run⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  obtain ⟨finish, same⟩ := body_lift_ok run
  refine ⟨flag, token, ticket, same ▸ cursor, ?_, ?_⟩
  · rintro rfl
    cases Result.ok_injective finish
    exact ⟨rfl, rfl⟩
  · rintro rfl
    obtain ⟨err, errEq, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have cancelledEq := errEq
    unfold limits.exceeded at errEq
    obtain ⟨diagnostic, _, errEq⟩ := bind_eq_ok errEq
    cases Result.ok_injective errEq
    exact ⟨diagnostic, cancelledEq, rfl, rfl⟩

end Layered.Stateful.EvalPollSim
