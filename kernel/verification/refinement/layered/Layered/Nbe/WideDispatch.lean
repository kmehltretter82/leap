import LeapRefinement.Host.PureRun
import Kernel

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.WideDispatch

variable {I : Type} {In Out : I → Type}
private abbrev Answer := core.result.Result nbe.V nbe.Fail × nbe.Engine

private noncomputable def route (check : Bool) (m : scope_backend.PackedMeta) (enabled : Bool)
    (child : MBody pureSignature I In Out Answer) :
    MBody pureSignature I In Out (Unit ⊕ Answer) :=
  if _ : check = true then
    (MBody.lift (scope_backend.PackedMeta.short_bound m)).bind fun width =>
    (MBody.lift (lift (UScalar.cast .U16 core.num.U64.BITS))).bind fun limit =>
    (if _ : width > limit then
      if _ : enabled = true then
        child.bind fun a =>
          MBody.lift (let (r, next) := a; Result.ok (Sum.inr (r, next) : Unit ⊕ Answer))
      else MBody.lift (.ok (.inl ()))
    else MBody.lift (.ok (.inl ()))).bind fun s =>
      MBody.lift (match s with
        | .inl _ => .ok (.inl ())
        | .inr _ => .ok s)
  else MBody.lift (.ok (.inl ()))

/-- A skipped wide call consumes no replies. A taken call is checked and
returns its own result, engine and cursor without further computation. -/
theorem run {check : Bool} {m : scope_backend.PackedMeta} {enabled : Bool}
    {child : MBody pureSignature I In Out Answer}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature} {out : Unit ⊕ Answer}
    (h : (route check m enabled child).evalWith cc (route check m enabled child).entry q =
      ok (out, rest)) :
    (out = .inl () ∧ rest = q) ∨ ∃ answer, out = .inr answer ∧ check = true ∧
      child.evalWith cc child.entry q = ok (answer, rest) := by
  unfold route at h
  by_cases checked : check = true
  case neg =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg checked).symm.trans h)
    exact .inl ⟨(Result.ok_injective ret).symm, same⟩
  replace h := (evalWith_dite_pos checked).symm.trans h
  obtain ⟨width, _, h⟩ := bind_lift_ok h
  obtain ⟨limit, _, h⟩ := bind_lift_ok h
  obtain ⟨s, mid, step, finish⟩ := MBody.evalWith_bind_ok h
  by_cases large : width > limit
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg large).symm.trans step)
    cases Result.ok_injective ret
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok finish
    exact .inl ⟨(Result.ok_injective ret).symm, same⟩
  replace step := (evalWith_dite_pos large).symm.trans step
  by_cases active : enabled = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg active).symm.trans step)
    cases Result.ok_injective ret
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok finish
    exact .inl ⟨(Result.ok_injective ret).symm, same⟩
  obtain ⟨⟨r, next⟩, _, call, step⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos active).symm.trans step)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases Result.ok_injective ret
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
  exact .inr ⟨(r, next), (Result.ok_injective ret).symm, checked, call⟩

private abbrev Choice := (nbe.Engine × nbe.EnvId) ⊕ Answer
private abbrev KeyResult := core.result.Result nbe.EnvId nbe.Fail × nbe.Engine

noncomputable def select (en : nbe.Engine) (env : nbe.EnvId) (e : U32) (mode : Bool)
    (project : nbe.Engine → Body pureSignature KeyResult) :
    MBody pureSignature I In Out Choice :=
  if _ : mode = true then MBody.lift (.ok (.inl (en, env)))
  else if _ : en.first_trial_env = nbe.NONE then
    if _ : core.option.Option.is_none en.probe = true then
      (MBody.lift (lift (UScalar.cast .Usize e))).bind fun index =>
      (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref en.t)).bind fun storage =>
      (MBody.lift (scope_backend.Storage.base_node_len storage)).bind fun size =>
      if _ : index < size then
        (MBody.lift (nbe.Engine.project_wide en env)).bind fun a =>
          let (enabled, mid) := a
          if _ : enabled = true then
            (MBody.ofBody (project mid)).bind fun ans =>
              MBody.lift (let (r, next) := ans
                match r with
                | .Ok k => .ok (.inl (next, k))
                | .Err f => .ok (.inr (.Err f, next)))
          else MBody.lift (.ok (.inl (mid, env)))
      else MBody.lift (.ok (.inl (en, env)))
    else MBody.lift (.ok (.inl (en, env)))
  else MBody.lift (.ok (.inl (en, env)))

/-- Admission only writes the countdown. Only an admitted projection can
consume replies or select a different key. -/
theorem selection {en : nbe.Engine} {env : nbe.EnvId} {e : U32} {mode : Bool}
    {project : nbe.Engine → Body pureSignature KeyResult} {out : Choice}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    (run : let b := select en env e mode project
      b.evalWith cc b.entry q = ok (out, rest)) :
    (out = .inl (en, env) ∧ rest = q) ∨
    ∃ enabled mid, mode ≠ true ∧ en.first_trial_env = nbe.NONE ∧
      nbe.Engine.project_wide en env = ok (enabled, mid) ∧
      ((out = .inl (mid, env) ∧ rest = q) ∨
       ∃ r next, enabled = true ∧
         (project mid).eval (project mid).entry q = ok ((r, next), rest) ∧
         out = match r with
           | .Ok k => .inl (next, k)
           | .Err f => .inr (.Err f, next)) := by
  dsimp only [select] at run
  by_cases active : mode = true
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos active).symm.trans run)
    exact .inl ⟨(Result.ok_injective ret).symm, rfl⟩
  replace run := (evalWith_dite_neg active).symm.trans run
  by_cases trial : en.first_trial_env = nbe.NONE
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg trial).symm.trans run)
    exact .inl ⟨(Result.ok_injective ret).symm, rfl⟩
  replace run := (evalWith_dite_pos trial).symm.trans run
  by_cases quiet : core.option.Option.is_none en.probe = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg quiet).symm.trans run)
    exact .inl ⟨(Result.ok_injective ret).symm, rfl⟩
  replace run := (evalWith_dite_pos quiet).symm.trans run
  obtain ⟨index, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨size, _, run⟩ := bind_lift_ok run
  by_cases frozen : index < size
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg frozen).symm.trans run)
    exact .inl ⟨(Result.ok_injective ret).symm, rfl⟩
  replace run := (evalWith_dite_pos frozen).symm.trans run
  obtain ⟨⟨enabled, mid⟩, admission, run⟩ := bind_lift_ok run
  refine .inr ⟨enabled, mid, active, trial, admission, ?_⟩
  by_cases ready : enabled = true
  case neg =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg ready).symm.trans run)
    exact .inl ⟨(Result.ok_injective ret).symm, same⟩
  obtain ⟨⟨r, next⟩, _, key, finish⟩ := bind_body_ok ((evalWith_dite_pos ready).symm.trans run)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
  refine .inr ⟨r, next, ready, key, ?_⟩
  cases r <;> exact (Result.ok_injective ret).symm

theorem countdown {en next : nbe.Engine} {env : nbe.EnvId} {enabled : Bool}
    (run : nbe.Engine.project_wide en env = ok (enabled, next)) :
    ∃ remaining, next = { en with wide_remaining := remaining } := by
  unfold nbe.Engine.project_wide at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run; exact ⟨_, rfl⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact ⟨_, rfl⟩

/-- Only a changed key needs a second lookup. An unchanged key or a stamp
mismatch continues to the same guarded call as a cache miss. -/
theorem lookup {mid : nbe.Engine} {key : nbe.EnvId} {e stamp : U32} {different : Bool}
    {s : nbe.EnvId ⊕ Answer}
    (run : (if different then do
      let k ← table.pack key e
      let o ← nbe.region.Engine.lookup_infer mid k
      let step : Unit ⊕ Answer ← match o with
        | none => ok (.inl ())
        | some pr =>
          Aeneas.Std.uncurry (fun t sc =>
          if sc = stamp then ok (.inr (.Ok t, mid)) else ok (.inl ())) pr
      match step with
      | .inl _ => ok (Sum.inl key)
      | .inr p => ok (Sum.inr p)
    else ok (Sum.inl key)) = ok s) :
    s = .inl key ∨ ∃ k t, s = .inr (.Ok t, mid) ∧ table.pack key e = ok k ∧
      nbe.region.Engine.lookup_infer mid k = ok (some (t, stamp)) := by
  split at run
  · obtain ⟨_, pack, run⟩ := bind_eq_ok run
    obtain ⟨o, lookup, run⟩ := bind_eq_ok run
    obtain ⟨_, check, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      cases Result.ok_injective check
      exact .inl (Result.ok_injective run).symm
    | some pr =>
      obtain ⟨t, sc⟩ := pr
      simp only [Aeneas.Std.uncurry_apply_pair] at check
      split at check
      · rename_i eq
        subst sc
        cases Result.ok_injective check
        exact .inr ⟨_, _, (Result.ok_injective run).symm, pack, lookup⟩
      · cases Result.ok_injective check
        exact .inl (Result.ok_injective run).symm
  · exact .inl (Result.ok_injective run).symm

end Layered.Nbe.WideDispatch
