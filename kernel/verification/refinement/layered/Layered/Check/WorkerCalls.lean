import Kernel
import LeapRefinement.Fixpoint

/-! # The signature check and native retries of a declaration worker -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- Installing an attempt budget changes only the budget and the admission threshold. -/
theorem attempt_fields {e out : nbe.Engine} {budget : limits.Budget}
    (call : nbe.Engine.start_attempt e budget = ok out) :
    ∃ threshold, out = { e with budget, region_at := threshold } := by
  unfold nbe.Engine.start_attempt at call
  obtain ⟨limited, _, call⟩ := bind_eq_ok call
  cases limited
  · obtain ⟨threshold, _, call⟩ := bind_eq_ok call
    exact ⟨threshold, (Result.ok_injective call).symm⟩
  · exact ⟨_, (Result.ok_injective call).symm⟩


abbrev WorkerVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- A chain of field tests that stops at the first unequal field, negated, decides inequality. -/
private theorem chain_ne {A B C D E F G : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] [Decidable F] [Decidable G] {r : Bool}
    (h : (do
        let lift ← do
          let b ← (if A then (if B then (if C then (if D then (if E then ok (decide F) else ok false)
            else ok false) else ok false) else ok false) else ok false : Result Bool)
          if b = true then ok (decide G) else ok false
        ok (decide ¬lift = true) : Result Bool) = ok r) :
    r = true ↔ ¬(A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) := by
  split_ifs at h <;> simp only [bind_ok] at h <;> (split_ifs at h) <;> cases r <;> simp_all

/-- The inequality test of two terms checkpoints decides their equality. -/
theorem terms_checkpoint_ne {a b : term.TermsCheckpoint} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint a b = Result.ok r) :
    (r = true ↔ a ≠ b) := by
  obtain ⟨⟨p, e, l, w, n, s⟩, v⟩ := a
  obtain ⟨⟨p', e', l', w', n', s'⟩, v'⟩ := b
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
    scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq] at h
  rw [chain_ne h, ne_eq, term.TermsCheckpoint.mk.injEq, scope_backend.StorageCheckpoint.mk.injEq, and_assoc,
    and_assoc, and_assoc, and_assoc, and_assoc]

/-- Signature validation returns its verdict with the terms selected by the checkpoint test. -/
theorem validate_signature_calls {t ev ctx decl r out}
    (run : parse.validate_signature t ev ctx decl = Result.ok (r, out)) :
    ∃ base checked mark,
      term.Terms.checkpoint t = Result.ok base ∧ builtins.validate t ev ctx decl = Result.ok (r, checked) ∧
      term.Terms.checkpoint checked = Result.ok mark ∧
      ((mark = base ∧ out = checked) ∨ (mark ≠ base ∧ term.Terms.rewind checked base = Result.ok out)) := by
  unfold parse.validate_signature at run
  obtain ⟨base, hb, run⟩ := bind_eq_ok run
  obtain ⟨⟨verdict, checked⟩, hv, run⟩ := bind_eq_ok run
  obtain ⟨mark, hm, run⟩ := bind_eq_ok run
  obtain ⟨b, hne, run⟩ := bind_eq_ok run
  have cmp := terms_checkpoint_ne hne
  split at run
  · rename_i h
    obtain ⟨rewound, hr, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨base, checked, mark, hb, hv, hm, .inr ⟨cmp.1 h, hr⟩⟩
  · rename_i h
    cases Result.ok_injective run
    exact ⟨base, _, mark, hb, hv, hm, .inl ⟨Classical.byContradiction fun ne => h (cmp.2 ne), rfl⟩⟩

/-- A job selects the store of its context and checks its declaration. -/
theorem worker_job_calls {t ev store job out}
    (run : parse.check_job t ev store job = Result.ok out) :
    ∃ selected, nbe.Store.for_context store job.context = Result.ok selected ∧
      check.check_declaration t ev job.context selected job.decl job.value job.theorem
        job.limits = Result.ok out := by
  unfold parse.check_job at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  obtain ⟨selected, hs, run⟩ := bind_eq_ok run
  exact ⟨selected, hs, run⟩

/-- Every native attempt gets a new budget. Only the first pass enables speculation. -/
def WorkerAttempt (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (t : term.Terms) (s : nbe.Store)
    (pass : Option Usize) (checked : nbe.Engine) (r : WorkerVerdict) (wanted : Option U32) : Prop :=
  ∃ frozen ps en demand enabled depth limited budget started inner,
    term.Terms.frozen t = Result.ok frozen ∧ alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = Result.ok ps ∧
    nbe.Engine.new lim.config t (some frozen) ev ctx s ps d.unsafe_ d.partial = Result.ok en ∧
    nbe.Engine.native_on_demand en = Result.ok demand ∧
    (if core.option.Option.is_none pass then do
       let wide ← nbe.Engine.enable_wide_inference demand
       nbe.Engine.enable_probe_pool wide
     else ok demand) = ok enabled ∧
    limits.Limits.impl.max_rec_depth lim = Result.ok depth ∧
    nbe.Engine.limit_recursion enabled depth = Result.ok limited ∧ limits.Budget.from lim = Result.ok budget ∧
    nbe.Engine.start_attempt limited budget = Result.ok started ∧
    check.check_typed started d value thm = Result.ok (inner, checked) ∧
    limits.Budget.finish checked.budget inner = Result.ok r ∧ nbe.Engine.impl.wanted checked = Result.ok wanted

abbrev WorkerOutput := term.Terms × nbe.Store × env.Decl × Option Usize × WorkerVerdict

def WorkerDecision (pass : Option Usize) (r : WorkerVerdict) (frames speculative retry : Bool) : Prop :=
  if core.option.Option.is_some pass then retry = false else
  ∃ view, core.result.Result.as_ref r = ok view ∧
    core.result.Result.is_err_and
      check.check_declaration.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ErrorDiagnosticBool
      view (frames, speculative) = ok retry

/-- A deciding pass starts from the entry checkpoint and at most the image seed. -/
def WorkerRewind (ctx : synthetic.Context) (lim : limits.Limits) (base : term.TermsCheckpoint)
    (t : term.Terms) (s : nbe.Store) (fresh : term.Terms) (selected : nbe.Store) (size : Usize)
    (poll : WorkerVerdict) : Prop :=
  ∃ seed raw budget after,
    nbe.Store.size s = ok size ∧ nbe.Store.into_seed s = ok seed ∧ term.Terms.rewind t base = ok fresh ∧
    (match seed with
      | none => nbe.Store.Insts.CoreDefaultDefault.default
      | some image => nbe.Store.pooled none image) = ok raw ∧
    nbe.Store.for_context raw ctx = ok selected ∧ limits.Budget.from lim = ok budget ∧
    limits.Budget.check_cancel budget = ok (poll, after)

/-- Native authorization preserves the pass. A rewind enters the deciding pass once,
and an interrupted transition ends the chain without starting another attempt. -/
inductive WorkerAttempts (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (base : term.TermsCheckpoint) :
    term.Terms → nbe.Store → Option Usize → WorkerOutput → Prop
  | done {t s pass checked r frames nextTerms saved} :
      WorkerAttempt ev ctx d value thm lim t s pass checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision pass r frames saved.speculative false →
      WorkerAttempts ev ctx d value thm lim base t s pass (nextTerms, saved, d, pass, r)
  | decide {t s checked r frames nextTerms saved fresh selected size out} :
      WorkerAttempt ev ctx d value thm lim t s none checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision none r frames saved.speculative true →
      WorkerRewind ctx lim base nextTerms saved fresh selected size (.Ok ()) →
      WorkerAttempts ev ctx d value thm lim base fresh selected (some size) out →
      WorkerAttempts ev ctx d value thm lim base t s none out
  | cancelled {t s checked r frames nextTerms saved fresh selected size e} :
      WorkerAttempt ev ctx d value thm lim t s none checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision none r frames saved.speculative true →
      WorkerRewind ctx lim base nextTerms saved fresh selected size (.Err e) →
      WorkerAttempts ev ctx d value thm lim base t s none (fresh, selected, d, some size, .Err e)
  | native {t s pass checked r op budget nextTerms saved vs back b resumed updated out} :
      WorkerAttempt ev ctx d value thm lim t s pass checked r (some op) →
      limits.Budget.check_cancel checked.budget = ok (.Ok (), budget) →
      nbe.Engine.into_native_retry { checked with budget } = ok (nextTerms, saved) →
      nbe.Store.verdicts saved = ok (vs, back) →
      native.authorized nextTerms ev ctx vs op = ok (b, resumed, updated) →
      WorkerAttempts ev ctx d value thm lim base resumed (back updated) pass out →
      WorkerAttempts ev ctx d value thm lim base t s pass out
  | interrupted {t s pass checked r op budget nextTerms saved e} :
      WorkerAttempt ev ctx d value thm lim t s pass checked r (some op) →
      limits.Budget.check_cancel checked.budget = ok (.Err e, budget) →
      nbe.Engine.into_parts { checked with budget } = ok (nextTerms, saved) →
      WorkerAttempts ev ctx d value thm lim base t s pass (nextTerms, saved, d, pass, .Err e)

theorem worker_attempts_of_loop (ev ctx d value thm lim base) :
    ∀ t s pass out, check.check_declaration_loop t ev ctx s d value thm lim base pass = Result.ok out →
      WorkerAttempts ev ctx d value thm lim base t s pass out := by
  partial_induct check.check_declaration_loop
  intro loop ih t s pass out run
  obtain ⟨frozen, hf, run⟩ := bind_eq_ok run
  obtain ⟨ps, hp, run⟩ := bind_eq_ok run
  obtain ⟨en, he, run⟩ := bind_eq_ok run
  obtain ⟨demand, hd, run⟩ := bind_eq_ok run
  obtain ⟨enabled, enable, run⟩ := bind_eq_ok run
  obtain ⟨depth, hl, run⟩ := bind_eq_ok run
  obtain ⟨limited, hlim, run⟩ := bind_eq_ok run
  obtain ⟨budget, hb, run⟩ := bind_eq_ok run
  obtain ⟨started, start, run⟩ := bind_eq_ok run
  obtain ⟨⟨inner, checked⟩, hc, run⟩ := bind_eq_ok run
  obtain ⟨r, hr, run⟩ := bind_eq_ok run
  obtain ⟨wanted, hw, run⟩ := bind_eq_ok run
  have attempt : WorkerAttempt ev ctx d value thm lim t s pass checked r wanted :=
    ⟨frozen, ps, en, demand, enabled, depth, limited, budget, started, inner,
     hf, hp, he, hd, enable, hl, hlim, hb, start, hc, hr, hw⟩
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  cases wanted with
  | some op =>
    obtain ⟨⟨poll, after⟩, hpoll, branch⟩ := bind_eq_ok branch
    cases poll with
    | Ok u =>
      cases u
      obtain ⟨⟨nextTerms, saved⟩, hs, branch⟩ := bind_eq_ok branch
      obtain ⟨⟨vs, back⟩, hv, branch⟩ := bind_eq_ok branch
      obtain ⟨⟨b, resumed, updated⟩, ha, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      rw [bind_ok] at run
      exact .native attempt hpoll hs hv ha (ih _ _ _ _ run)
    | Err e =>
      obtain ⟨⟨nextTerms, saved⟩, hs, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      obtain ⟨_, final, run⟩ := bind_eq_ok run
      cases Result.ok_injective final
      cases Result.ok_injective run
      exact .interrupted attempt hpoll hs
  | none =>
    obtain ⟨frames, exhausted, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨nextTerms, saved⟩, hs, branch⟩ := bind_eq_ok branch
    obtain ⟨choice, decide, branch⟩ := bind_eq_ok branch
    have finish (eq : choice = .inl saved) (h : WorkerDecision pass r frames saved.speculative false) :
        WorkerAttempts ev ctx d value thm lim base t s pass out := by
      subst choice
      simp only [bind_ok] at branch
      cases Result.ok_injective branch
      obtain ⟨_, final, run⟩ := bind_eq_ok run
      cases Result.ok_injective final
      cases Result.ok_injective run
      exact .done attempt exhausted hs h
    split at decide
    · rename_i h
      exact finish (Result.ok_injective decide).symm (by unfold WorkerDecision; rw [ite_eq_left h])
    · rename_i h
      obtain ⟨view, hv, decide⟩ := bind_eq_ok decide
      obtain ⟨retry, hd', decide⟩ := bind_eq_ok decide
      have decision : WorkerDecision pass r frames saved.speculative retry := by
        unfold WorkerDecision
        rw [ite_eq_right h]
        exact ⟨view, hv, hd'⟩
      split at decide
      · rename_i yes
        subst retry
        cases pass with
        | some size => exact (h rfl).elim
        | none =>
          obtain ⟨_, _, decide⟩ := bind_eq_ok decide
          obtain ⟨size, hsize, decide⟩ := bind_eq_ok decide
          obtain ⟨seed, hseed, decide⟩ := bind_eq_ok decide
          obtain ⟨fresh, rewind, decide⟩ := bind_eq_ok decide
          obtain ⟨raw, select, decide⟩ := bind_eq_ok decide
          obtain ⟨selected, context, decide⟩ := bind_eq_ok decide
          obtain ⟨budget', init, decide⟩ := bind_eq_ok decide
          obtain ⟨⟨poll, after⟩, hpoll, decide⟩ := bind_eq_ok decide
          have reset : WorkerRewind ctx lim base nextTerms saved fresh selected size poll :=
            ⟨seed, raw, budget', after, hsize, hseed, rewind, select, context, init, hpoll⟩
          cases poll with
          | Ok u =>
            cases u
            cases Result.ok_injective decide
            simp only [bind_ok] at branch
            cases Result.ok_injective branch
            simp only [bind_ok] at run
            exact .decide attempt exhausted hs decision reset (ih _ _ _ _ run)
          | Err e =>
            cases Result.ok_injective decide
            simp only [bind_ok] at branch
            cases Result.ok_injective branch
            obtain ⟨_, final, run⟩ := bind_eq_ok run
            cases Result.ok_injective final
            cases Result.ok_injective run
            exact .cancelled attempt exhausted hs decision reset
      · rename_i no
        have eq : retry = false := Bool.eq_false_iff.mpr no
        subst retry
        exact finish (Result.ok_injective decide).symm decision

/-- The wrapper records the first pass size and attaches only the final diagnostic. -/
theorem worker_declaration_calls {t ev ctx s d value thm lim nextTerms saved r}
    (run : check.check_declaration t ev ctx s d value thm lim = Result.ok (nextTerms, saved, r)) :
    synthetic.Context.impl.live ctx = Result.ok false ∧
    ∃ base lastStore lastDecl pass last, term.Terms.checkpoint t = ok base ∧
      WorkerAttempts ev ctx d value thm lim base t s none (nextTerms, lastStore, lastDecl, pass, last) ∧
      (match pass with
        | none => ok lastStore
        | some size => nbe.Store.record_first_pass lastStore size) = ok saved ∧
      (match last with
        | .Ok () => r = .Ok ()
        | .Err e => ∃ diag attached, check.declaration_error e nextTerms lastDecl value = Result.ok diag ∧
            error.ErrorDiagnostic.attach diag nextTerms ev = Result.ok attached ∧ r = .Err attached) := by
  unfold check.check_declaration at run
  obtain ⟨live, test, run⟩ := bind_eq_ok run
  obtain ⟨_, guard, run⟩ := bind_eq_ok run
  have dead : live = false := by cases live <;> simp_all [massert]
  refine ⟨dead ▸ test, ?_⟩
  obtain ⟨base, mark, run⟩ := bind_eq_ok run
  obtain ⟨⟨nextTerms', saved', lastDecl, pass, last⟩, hl, run⟩ := bind_eq_ok run
  obtain ⟨recorded, record, run⟩ := bind_eq_ok run
  obtain ⟨verdict, hv, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  refine ⟨base, saved', lastDecl, pass, last, mark, worker_attempts_of_loop _ _ _ _ _ _ _ _ _ _ _ hl, record, ?_⟩
  cases last with
  | Ok u => cases u; exact (Result.ok_injective hv).symm
  | Err e =>
    obtain ⟨diag, hd, hv⟩ := bind_eq_ok hv
    obtain ⟨attached, ha, hv⟩ := bind_eq_ok hv
    exact ⟨diag, attached, hd, ha, (Result.ok_injective hv).symm⟩

end Layered.Check
