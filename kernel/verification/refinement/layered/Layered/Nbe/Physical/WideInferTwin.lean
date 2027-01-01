import Layered.Nbe.WideDispatch
import Layered.Nbe.Physical.WideKeyTwin
import LeapRefinement.Host.Twin.Bodies.L015_0

/-! # The control flow of checked wide inference

The only recursive call follows a prefix of false polls. A direct exit either
has such a prefix or reports the cancellation that ended key construction.
The depth guard and the cache write leave the worker's projections intact. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe

namespace Layered.Nbe.Physical.WidePoll

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Calls := ∀ i, In i → Core pureSignature (Out i)
private abbrev Answer := core.result.Result nbe.V nbe.Fail
private abbrev Choice := (nbe.Engine × nbe.EnvId) ⊕ (Answer × nbe.Engine)
variable {q rest : Cursor pureSignature} {en out : nbe.Engine} {r : Answer}

theorem fields_aborted (same : fields out = fields en) : out.aborted = en.aborted := by
  simp only [fields, Prod.mk.injEq] at same
  exact same.2.2.2.2.2.2.2.2.2.2.2.2.2.1

def FailureFrame (en out : nbe.Engine) : Prop :=
  out.failure = en.failure ∨ ∃ d, out.failure = some (.Error (.Unsupported d)) ∧ d.storage = none

private theorem resource_storage {d ex msg} (run : error.Diagnostic.resource ex msg = ok d) :
    d.storage = none := by
  unfold error.Diagnostic.resource at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

private theorem limit_storage {d ex} (run : limits.exceeded ex = ok (.Unsupported d)) :
    d.storage = none := by
  unfold limits.exceeded at run
  cases ex <;> obtain ⟨_, resource, run⟩ := bind_eq_ok run <;>
    cases Result.ok_injective run <;> exact resource_storage resource

/-- Before any recursive call only resource diagnostics can be installed. -/
def Direct (q rest : Cursor pureSignature) (en out : nbe.Engine) (r : Answer) : Prop :=
  fields out = fields en ∧
  ((Passed q rest ∧ FailureFrame en out) ∨
    ∃ f err, r = .Err f ∧ Stopped q rest out.budget err ∧ out.failure = some (.Error err))

theorem Direct.failure (h : Direct q rest en out r) : FailureFrame en out := by
  rcases h.2 with ⟨_, keep⟩ | ⟨_, _, _, ⟨_, _, _, _, d, diag, rfl⟩, failure⟩
  · exact keep
  · exact .inr ⟨d, failure, limit_storage diag⟩

private def Selected (q rest : Cursor pureSignature) (en : nbe.Engine) : Choice → Prop
  | .inl (mid, _) => fields mid = fields en ∧ Passed q rest ∧ mid.failure = en.failure
  | .inr (res, next) => Direct q rest en next res

private theorem selected {env : nbe.EnvId} {e : U32} {mode : Bool} {s : Choice} {cc : Calls}
    (run : let b := WideDispatch.select (In := In) (Out := Out) en env e mode (fun mid => Engine.wide_key mid env e)
      b.evalWith cc b.entry q = ok (s, rest)) :
    Selected q rest en s := by
  rcases WideDispatch.selection (en := en) (env := env) (e := e) (mode := mode)
      (project := fun mid => Engine.wide_key mid env e) run with
    ⟨rfl, rfl⟩ | ⟨_, mid, _, _, project, branch⟩
  · exact ⟨rfl, .refl _, rfl⟩
  obtain ⟨remaining, rfl⟩ := WideDispatch.countdown project
  rcases branch with ⟨rfl, rfl⟩ | ⟨answer, next, _, key, rfl⟩
  · exact ⟨rfl, .refl _, rfl⟩
  rcases key_trace key with ⟨same, trace⟩ | ⟨same, passed, f, d, rfl, diag, failure⟩
  · cases answer with
    | Ok => exact ⟨same, trace⟩
    | Err f =>
      obtain ⟨err, stop, failure⟩ := trace
      exact ⟨same, .inr ⟨f, err, rfl, stop, failure⟩⟩
  · exact ⟨same, .inl ⟨passed, .inr ⟨d, failure, limit_storage diag⟩⟩⟩

private theorem finish {key : nbe.EnvId} {e stamp : U32} {ans : Answer}
    (run : (match (generalizing := false) r with
      | .Ok t => do
        let k ← table.pack key e
        let next ← nbe.region.Engine.insert_infer en k (t, stamp)
        ok (r, next)
      | .Err _ => ok (r, en)) = ok (ans, out)) :
    ans = r ∧ fields out = fields en ∧ out.failure = en.failure ∧ out.budget = en.budget := by
  cases r with
  | Err => cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  | Ok =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, write, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    unfold nbe.region.Engine.insert_infer at write
    split at write <;> obtain ⟨_, _, write⟩ := bind_eq_ok write <;>
      cases Result.ok_injective write <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem infer_trace {env : nbe.EnvId} {e stamp : U32} {p : scope_backend.PackedNode} {cc : Calls}
    (run : let b := Engine.infer_wide.member (en, env, e, p, stamp)
      b.evalWith cc b.entry q = ok ((r, out), rest)) :
    Direct q rest en out r ∨
      ∃ cursor mid key done, Passed q cursor ∧ fields mid = fields en ∧ mid.failure = en.failure ∧
        cc Engine.infer_wide.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
          ((key, e, p), mid) cursor = ok ((r, done), rest) ∧
        fields out = fields done ∧ out.failure = done.failure ∧ out.budget = done.budget := by
  dsimp only at run
  rw [Engine.infer_wide.member.eq_body] at run
  dsimp only at run
  obtain ⟨mode, _, run⟩ := bind_lift_ok run
  obtain ⟨s, cursor, select, run⟩ := MBody.evalWith_bind_ok run
  have front := selected (en := en) (env := env) (e := e) (mode := mode) (cc := cc) select
  rcases s with ⟨mid, key⟩ | ⟨ans, next⟩
  · obtain ⟨same, passed, failure⟩ := front
    obtain ⟨different, _, run⟩ := bind_lift_ok run
    obtain ⟨_, lookup, run⟩ := bind_lift_ok run
    rcases WideDispatch.lookup (different := different) (mid := mid) (key := key) (e := e) (stamp := stamp)
      lookup with rfl | ⟨_, _, rfl, _, _⟩
    · obtain ⟨⟨value, done⟩, _, guard, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, kept, diagnostic, budget⟩ := finish (key := key) (e := e) (stamp := stamp) ret
      obtain ⟨depth, _, guard⟩ := bind_lift_ok guard
      by_cases over : depth > mid.depth_limit
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guard)
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        obtain ⟨⟨_, _⟩, fail, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        unfold nbe.Engine.fail_depth_limit at fail
        obtain ⟨d, resource, fail⟩ := bind_eq_ok fail
        obtain ⟨_, conv, fail⟩ := bind_eq_ok fail
        cases Result.ok_injective conv
        cases Result.ok_injective fail
        exact .inl ⟨kept.trans same, .inl ⟨passed, .inr ⟨d, diagnostic, resource_storage resource⟩⟩⟩
      replace guard := (evalWith_dite_neg over).symm.trans guard
      obtain ⟨⟨_, next⟩, _, call, guard⟩ := bind_call_ok guard
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guard
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .inr ⟨_, { mid with depth }, key, next, passed, same, failure, call, kept, diagnostic, budget⟩
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .inl ⟨same, .inl ⟨passed, .inl failure⟩⟩
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .inl front

end Layered.Nbe.Physical.WidePoll
