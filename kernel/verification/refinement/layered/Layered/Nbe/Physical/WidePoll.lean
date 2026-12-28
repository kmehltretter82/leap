import Layered.Stateful.PollTrace

/-! # Polls during wide-key construction

A table operation can return an ordinary answer after any number of false
polls. Its only error is a terminal interrupt. The budget and the diagnostic
come from that poll, even if a partially built split has to be discarded. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Statement Leap.EndStatement
open Layered.Stateful.EvalPollSim

namespace Layered.Nbe.Physical.WidePoll

variable {q mid rest : Cursor pureSignature}

def Passed (q rest : Cursor pureSignature) : Prop :=
  ∃ used, q = used ++ rest ∧ AllFalsePolls used

def Stopped (q rest : Cursor pureSignature) (budget : limits.Budget)
    (err : error_ast.Error error.Diagnostic) : Prop :=
  ∃ used, q = used ++ rest ∧ TerminalTruePoll used ∧ budget.reached = some .Cancelled ∧
    ∃ d, limits.exceeded .Cancelled = ok (.Unsupported d) ∧ err = .Unsupported d

theorem Passed.refl (q : Cursor pureSignature) : Passed q q := ⟨[], rfl, fun _ h => nomatch h⟩

theorem Passed.trans (h : Passed q mid) (tail : Passed mid rest) : Passed q rest := by
  obtain ⟨a, rfl, front⟩ := h
  obtain ⟨b, rfl, back⟩ := tail
  exact ⟨a ++ b, (List.append_assoc ..).symm, allFalsePolls_append.mpr ⟨front, back⟩⟩

theorem Passed.stop {b e} (h : Passed q mid) (tail : Stopped mid rest b e) : Stopped q rest b e := by
  obtain ⟨a, rfl, front⟩ := h
  obtain ⟨u, rfl, last, reached, err⟩ := tail
  exact ⟨a ++ u, (List.append_assoc ..).symm, last.prepend_false front, reached, err⟩

def Outcome {α : Type} (q rest : Cursor pureSignature) (b : limits.Budget) :
    core.result.Result α (error_ast.Error error.Diagnostic) → Prop
  | .Ok _ => Passed q rest
  | .Err e => Stopped q rest b e

theorem Passed.thenOutcome {α : Type} {b} {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : Passed q mid) (tail : Outcome mid rest b r) : Outcome q rest b r := by
  cases r with
  | Ok => exact h.trans tail
  | Err => exact h.stop tail

theorem check {b b' : limits.Budget} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : (Twin.Body.Kernel.limits.Budget.check_cancel b).eval
      (Twin.Body.Kernel.limits.Budget.check_cancel b).entry q = ok ((r, b'), rest)) :
    Outcome q rest b' r := by
  obtain ⟨flag, tok, ticket, cursor, off, on⟩ := budget_check_cancel_poll run
  cases flag with
  | false =>
    obtain ⟨rfl, _⟩ := off rfl
    refine ⟨[⟨.cancelPoll, b.cancel, (false, tok), ticket⟩], cursor, ?_⟩
    intro x hx a value a' i same
    cases List.mem_singleton.mp hx
    cases same
    rfl
  | true =>
    obtain ⟨d, diag, rfl, rfl⟩ := on rfl
    exact ⟨[⟨.cancelPoll, b.cancel, (true, tok), ticket⟩], cursor,
      ⟨⟨[], _, _, _, [], rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, rfl, d, diag, rfl⟩

end Layered.Nbe.Physical.WidePoll
