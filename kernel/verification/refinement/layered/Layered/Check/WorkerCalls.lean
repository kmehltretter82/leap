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
private theorem chain_ne {A B C D E F G H : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] [Decidable F] [Decidable G] [Decidable H] {r : Bool}
    (h : (do
        let lift ← do
          let b ← (if A then (if B then (if C then (if D then (if E then (if F then ok (decide G) else ok false) else ok false)
            else ok false) else ok false) else ok false) else ok false : Result Bool)
          if b = true then ok (decide H) else ok false
        ok (decide ¬lift = true) : Result Bool) = ok r) :
    r = true ↔ ¬(A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H) := by
  split_ifs at h <;> simp only [bind_ok] at h <;> (split_ifs at h) <;> cases r <;> simp_all

/-- The inequality test of two terms checkpoints decides their equality. -/
theorem terms_checkpoint_ne {a b : term.TermsCheckpoint} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint a b = Result.ok r) :
    (r = true ↔ a ≠ b) := by
  obtain ⟨⟨p, e, l, w, n, s, bs⟩, v⟩ := a
  obtain ⟨⟨p', e', l', w', n', s', bs'⟩, v'⟩ := b
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
    scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq] at h
  rw [chain_ne h, ne_eq, term.TermsCheckpoint.mk.injEq, scope_backend.StorageCheckpoint.mk.injEq, and_assoc,
    and_assoc, and_assoc, and_assoc, and_assoc, and_assoc]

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

abbrev WorkerError := error_ast.Error error.Diagnostic

/-- A restart without a saved error is the ordinary pass. Only the full comparison
pass carries a refusal, which is the resource error from the ordinary pass. -/
inductive WorkerChoice where
  | stop
  | retry (refusal : Option WorkerError)

/-- The first pass can retry a speculative failure or a resource error. The
ordinary pass can retry only a resource error after an argument trial expired.
Native discovery accumulates this evidence within a pass. -/
def WorkerDecision (peak : Option Usize) (refusal : Option WorkerError) (expired : Bool)
    (r : WorkerVerdict) (frames speculative : Bool) (choice : WorkerChoice) : Prop :=
  match r with
  | .Ok _ => choice = .stop
  | .Err e =>
    match peak, refusal with
    | none, _ =>
      ∃ limit, check.retry_limit e frames = ok limit ∧
        if limit then choice = .retry none
        else if speculative then
          ∃ kind, error.ErrorDiagnostic.exception e = ok kind ∧
            choice = match kind with
            | .Interrupted => .stop
            | _ => .retry none
        else choice = .stop
    | some _, none =>
      if expired then
        ∃ limit, check.retry_limit e frames = ok limit ∧
          choice = if limit then .retry (some e) else .stop
      else choice = .stop
    | some _, some _ => choice = .stop

/-- Every native attempt gets a new budget. Only the first pass enables speculation. -/
def WorkerAttempt (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (t : term.Terms) (s : nbe.Store)
    (peak : Option Usize) (refusal : Option WorkerError) (prior expired : Bool)
    (checked : nbe.Engine) (r : WorkerVerdict) (wanted : Option U32) : Prop :=
  ∃ frozen ps en demand enabled depth limited budget started inner observed,
    term.Terms.frozen t = Result.ok frozen ∧ alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = Result.ok ps ∧
    nbe.Engine.new lim.config t (some frozen) ev ctx s ps d.unsafe_ d.partial = Result.ok en ∧
    nbe.Engine.native_on_demand en = Result.ok demand ∧
    (if core.option.Option.is_none peak then do
       let wide ← nbe.Engine.enable_wide_inference demand
       nbe.Engine.enable_probe_pool wide
     else if core.option.Option.is_some refusal then nbe.Engine.compare_full_spines demand
     else ok demand) = ok enabled ∧
    limits.Limits.impl.max_rec_depth lim = Result.ok depth ∧
    nbe.Engine.limit_recursion enabled depth = Result.ok limited ∧ limits.Budget.from lim = Result.ok budget ∧
    nbe.Engine.start_attempt limited budget = Result.ok started ∧
    check.check_typed started d value thm = Result.ok (inner, checked) ∧
    limits.Budget.finish checked.budget inner = Result.ok r ∧
    nbe.Engine.spine_probe_exhausted checked = Result.ok observed ∧ expired = (prior || observed) ∧
    nbe.Engine.impl.wanted checked = Result.ok wanted

abbrev WorkerOutput :=
  term.Terms × nbe.Store × env.Decl × limits.Limits × Option Usize × Option WorkerError × WorkerVerdict

/-- A rewind restores the entry checkpoint, retains only the image seed and
accounts for the largest store discarded so far. -/
def WorkerRewind (ctx : synthetic.Context) (lim : limits.Limits) (base : term.TermsCheckpoint)
    (t : term.Terms) (s : nbe.Store) (peak : Option Usize)
    (fresh : term.Terms) (selected : nbe.Store) (size : Usize)
    (poll : WorkerVerdict) : Prop :=
  ∃ current seed raw budget after,
    nbe.Store.size s = ok current ∧
    size = core.cmp.impls.OrdUsize.max current (core.option.Option.unwrap_or peak 0#usize) ∧
    nbe.Store.into_seed s = ok seed ∧ term.Terms.rewind t base = ok fresh ∧
    (match seed with
      | none => nbe.Store.Insts.CoreDefaultDefault.default
      | some image => nbe.Store.pooled none image) = ok raw ∧
    nbe.Store.for_context raw ctx = ok selected ∧ limits.Budget.from lim = ok budget ∧
    limits.Budget.check_cancel budget = ok (poll, after)

/-- Native discovery carries the expiration flag across attempts in the same pass.
A successful rewind starts the next pass with a fresh flag. A cancelled
rewind returns the interruption without installing a saved refusal. -/
inductive WorkerAttempts (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (base : term.TermsCheckpoint) :
    term.Terms → nbe.Store → Option Usize → Bool → Option WorkerError → WorkerOutput → Prop
  | done {t s peak prior refusal expired checked r frames nextTerms saved} :
      WorkerAttempt ev ctx d value thm lim t s peak refusal prior expired checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision peak refusal expired r frames saved.speculative .stop →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal (nextTerms, saved, d, lim, peak, refusal, r)
  | decide {t s peak prior refusal expired next checked r frames nextTerms saved fresh selected size out} :
      WorkerAttempt ev ctx d value thm lim t s peak refusal prior expired checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision peak refusal expired r frames saved.speculative (.retry next) →
      WorkerRewind ctx lim base nextTerms saved peak fresh selected size (.Ok ()) →
      WorkerAttempts ev ctx d value thm lim base fresh selected (some size) false next out →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal out
  | cancelled {t s peak prior refusal expired next checked r frames nextTerms saved fresh selected size e} :
      WorkerAttempt ev ctx d value thm lim t s peak refusal prior expired checked r none →
      limits.Budget.frames_exhausted checked.budget = ok frames →
      nbe.Engine.into_parts checked = ok (nextTerms, saved) →
      WorkerDecision peak refusal expired r frames saved.speculative (.retry next) →
      WorkerRewind ctx lim base nextTerms saved peak fresh selected size (.Err e) →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal (fresh, selected, d, lim, some size, refusal, .Err e)
  | native {t s peak prior refusal expired checked r op budget nextTerms saved vs back b resumed updated out} :
      WorkerAttempt ev ctx d value thm lim t s peak refusal prior expired checked r (some op) →
      limits.Budget.check_cancel checked.budget = ok (.Ok (), budget) →
      nbe.Engine.into_native_retry { checked with budget } = ok (nextTerms, saved) →
      nbe.Store.verdicts saved = ok (vs, back) →
      native.authorized nextTerms ev ctx vs op = ok (b, resumed, updated) →
      WorkerAttempts ev ctx d value thm lim base resumed (back updated) peak expired refusal out →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal out
  | interrupted {t s peak prior refusal expired checked r op budget nextTerms saved e} :
      WorkerAttempt ev ctx d value thm lim t s peak refusal prior expired checked r (some op) →
      limits.Budget.check_cancel checked.budget = ok (.Err e, budget) →
      nbe.Engine.into_parts { checked with budget } = ok (nextTerms, saved) →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal (nextTerms, saved, d, lim, peak, refusal, .Err e)

private theorem worker_rewind_calls {t mark s ctx lim peak clean size poll fresh}
    (run : check.rewind_pass t mark s ctx lim peak = ok ((clean, size, poll), fresh)) :
    WorkerRewind ctx lim mark t s peak fresh clean size poll := by
  unfold check.rewind_pass at run
  obtain ⟨current, measured, run⟩ := bind_eq_ok run
  simp only [lift, bind_ok] at run
  obtain ⟨seed, hseed, run⟩ := bind_eq_ok run
  obtain ⟨next, rewind, run⟩ := bind_eq_ok run
  obtain ⟨raw, init, run⟩ := bind_eq_ok run
  obtain ⟨selected, select, run⟩ := bind_eq_ok run
  obtain ⟨budget, hb, run⟩ := bind_eq_ok run
  obtain ⟨⟨answer, after⟩, hpoll, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact ⟨current, seed, raw, budget, after, measured, rfl, hseed, rewind, init, select, hb, hpoll⟩

/-- The worker's short-circuit tests keep the current store or request a clean pass. -/
def workerChoice (peak : Option Usize) (refusal : Option WorkerError)
    (expired frames : Bool) (err : WorkerError) (s : nbe.Store) :
    Result ((nbe.Store × Option WorkerError) ⊕ nbe.Store) :=
    if core.option.Option.is_none peak then do
      let limit ← check.retry_limit err frames
      let action ← if limit then ok (Sum.inl s : nbe.Store ⊕ nbe.Store) else do
        let stop ← if s.speculative then do
          let kind ← error.ErrorDiagnostic.exception err
          let interrupted ← match kind with
            | .Interrupted => ok true
            | _ => ok false
          if interrupted then ok (Sum.inl s : nbe.Store ⊕ nbe.Store) else ok (Sum.inr s)
        else ok (Sum.inl s)
        match stop with
        | Sum.inl st => ok (Sum.inr st)
        | Sum.inr st => ok (Sum.inl st)
      match action with
      | Sum.inl st => do
        core.mem.drop err
        ok (Sum.inl (st, none))
      | Sum.inr st => ok (Sum.inr st)
    else do
      let action ← if core.option.Option.is_none refusal then
          if expired then do
            let limit ← check.retry_limit err frames
            if limit then ok (Sum.inr (s, some err) : Unit ⊕ (nbe.Store × Option WorkerError)) else ok (Sum.inl ())
          else ok (Sum.inl ())
        else ok (Sum.inl ())
      match action with
      | Sum.inl _ => ok (Sum.inr s)
      | Sum.inr p => ok (Sum.inl p)

theorem worker_choice {peak : Option Usize} {refusal : Option WorkerError}
    {expired frames : Bool} {err : WorkerError} {s : nbe.Store}
    {out : (nbe.Store × Option WorkerError) ⊕ nbe.Store}
    (run : workerChoice peak refusal expired frames err s = ok out) :
    (out = .inr s ∧ WorkerDecision peak refusal expired (.Err err) frames s.speculative .stop) ∨
    ∃ next, out = .inl (s, next) ∧
      WorkerDecision peak refusal expired (.Err err) frames s.speculative (.retry next) := by
  unfold workerChoice at run
  cases peak with
  | none =>
    simp only [core.option.Option.is_none] at run
    obtain ⟨limit, hl, run⟩ := bind_eq_ok run
    cases limit
    · cases hs : s.speculative
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, bind_ok] at run
        exact .inl ⟨(Result.ok_injective run).symm, false, hl, by simp⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, branch, run⟩ := bind_eq_ok run
        obtain ⟨_, test, branch⟩ := bind_eq_ok branch
        obtain ⟨kind, hk, test⟩ := bind_eq_ok test
        split at test
        · rw [bind_ok] at test
          cases Result.ok_injective test
          cases Result.ok_injective branch
          exact .inl ⟨(Result.ok_injective run).symm, false, hl, by simp [hk]⟩
        · rw [bind_ok] at test
          cases Result.ok_injective test
          cases Result.ok_injective branch
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          refine .inr ⟨none, (Result.ok_injective run).symm, false, hl, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨kind, hk, ?_⟩
          split
          · contradiction
          · rfl
    · simp only [↓reduceIte, bind_ok, core.mem.drop] at run
      exact .inr ⟨none, (Result.ok_injective run).symm, true, hl, rfl⟩
  | some size =>
    cases refusal with
    | some _ =>
      exact .inl ⟨by simpa [core.option.Option.is_none, bind_ok] using run.symm, rfl⟩
    | none =>
      cases expired
      · exact .inl ⟨by simpa [core.option.Option.is_none, bind_ok] using run.symm, rfl⟩
      · simp only [core.option.Option.is_none, ↓reduceIte] at run
        obtain ⟨_, branch, run⟩ := bind_eq_ok run
        obtain ⟨limit, hl, branch⟩ := bind_eq_ok branch
        cases limit
        · cases Result.ok_injective branch
          exact .inl ⟨(Result.ok_injective run).symm, false, hl, rfl⟩
        · cases Result.ok_injective branch
          exact .inr ⟨some err, (Result.ok_injective run).symm, true, hl, rfl⟩

theorem WorkerDecision.saved {peak refusal expired err frames speculative next}
    (decision : WorkerDecision peak refusal expired (.Err err) frames speculative (.retry next)) :
    ∀ e, next = some e → e = err := by
  rintro e rfl
  cases peak with
  | none =>
    obtain ⟨limit, _, h⟩ := decision
    split at h
    · cases h
    split at h
    · obtain ⟨_, _, h⟩ := h
      split at h <;> cases h
    · cases h
  | some _ =>
    cases refusal with
    | some _ => cases decision
    | none =>
      cases expired with
      | false => cases decision
      | true =>
        obtain ⟨limit, _, h⟩ := decision
        split at h <;> cases h
        rfl

theorem worker_attempts_of_loop (ev ctx d value thm lim base) :
    ∀ t s peak prior refusal out,
       check.check_declaration_loop t ev ctx s d value thm lim base peak prior refusal = Result.ok out →
      WorkerAttempts ev ctx d value thm lim base t s peak prior refusal out := by
  partial_induct check.check_declaration_loop
  intro loop ih t s peak prior refusal out run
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
  obtain ⟨observed, ho, run⟩ := bind_eq_ok run
  obtain ⟨wanted, hw, run⟩ := bind_eq_ok run
  have attempt : WorkerAttempt ev ctx d value thm lim t s peak refusal prior (prior || observed) checked r wanted :=
    ⟨frozen, ps, en, demand, enabled, depth, limited, budget, started, inner, observed,
     hf, hp, he, hd, enable, hl, hlim, hb, start, hc, hr, ho, rfl, hw⟩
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
      exact .native attempt hpoll hs hv ha (ih _ _ _ _ _ _ run)
    | Err e =>
      obtain ⟨⟨nextTerms, saved⟩, hs, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      obtain ⟨_, final, run⟩ := bind_eq_ok run
      cases Result.ok_injective final
      cases Result.ok_injective run
      exact .interrupted attempt hpoll hs
  | none =>
    obtain ⟨frames, hf, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨nextTerms, saved⟩, hs, branch⟩ := bind_eq_ok branch
    obtain ⟨action, choose, branch⟩ := bind_eq_ok branch
    cases r with
    | Ok u =>
      cases u
      cases Result.ok_injective choose
      cases Result.ok_injective branch
      obtain ⟨_, final, run⟩ := bind_eq_ok run
      cases Result.ok_injective final
      cases Result.ok_injective run
      exact .done attempt hf hs rfl
    | Err err =>
      obtain ⟨choice, decide, choose⟩ := bind_eq_ok choose
      rcases worker_choice (peak := peak) (refusal := refusal) (expired := prior || observed)
          (frames := frames) (err := err) (s := saved) decide with
        ⟨rfl, stop⟩ | ⟨next, rfl, retry⟩
      · simp only [bind_ok] at choose
        cases Result.ok_injective choose
        cases Result.ok_injective branch
        obtain ⟨_, final, run⟩ := bind_eq_ok run
        cases Result.ok_injective final
        cases Result.ok_injective run
        exact .done attempt hf hs stop
      · obtain ⟨_, rewind, choose⟩ := bind_eq_ok choose
        obtain ⟨⟨⟨clean, size, poll⟩, fresh⟩, reset, rewind⟩ := bind_eq_ok rewind
        have post := worker_rewind_calls reset
        cases poll with
        | Ok u =>
          cases u
          cases Result.ok_injective rewind
          simp only [bind_ok] at choose
          cases Result.ok_injective choose
          cases Result.ok_injective branch
          rw [bind_ok] at run
          exact .decide attempt hf hs retry post (ih _ _ _ _ _ _ run)
        | Err e =>
          cases Result.ok_injective rewind
          simp only [bind_ok] at choose
          cases Result.ok_injective choose
          cases Result.ok_injective branch
          obtain ⟨_, final, run⟩ := bind_eq_ok run
          cases Result.ok_injective final
          cases Result.ok_injective run
          exact .cancelled attempt hf hs retry post

private theorem WorkerAttempts.fixed {ev ctx d value thm lim base t s peak prior refusal out}
    (h : WorkerAttempts ev ctx d value thm lim base t s peak prior refusal out) :
    out.2.2.1 = d ∧ out.2.2.2.1 = lim := by
  induction h with
  | native _ _ _ _ _ _ ih | decide _ _ _ _ _ _ ih => exact ih
  | done | interrupted | cancelled => exact ⟨rfl, rfl⟩

/-- After full comparison the wrapper discards the search state, polls and
selects the result before attaching a diagnostic. The declaration and limits
are the original ones throughout the chain. -/
theorem worker_declaration_calls {t ev ctx s d value thm lim nextTerms saved r}
    (run : check.check_declaration t ev ctx s d value thm lim = Result.ok (nextTerms, saved, r)) :
    synthetic.Context.impl.live ctx = Result.ok false ∧
    ∃ base child used peak refusal result lastStore capacity last,
      term.Terms.checkpoint t = ok base ∧
      WorkerAttempts ev ctx d value thm lim base t s none false none
        (child, used, d, lim, peak, refusal, result) ∧
      (match refusal with
        | none => (child, used, peak, result) = (nextTerms, lastStore, capacity, last)
        | some ordinary => ∃ size poll, capacity = some size ∧
            WorkerRewind ctx lim base child used peak nextTerms lastStore size poll ∧
            check.recovery_result ordinary result poll = ok last) ∧
      (match capacity with
        | none => ok lastStore
        | some size => nbe.Store.record_discarded_peak lastStore size) = ok saved ∧
      (match last with
        | .Ok () => r = .Ok ()
        | .Err e => ∃ diag attached, check.declaration_error e nextTerms d value = Result.ok diag ∧
            error.ErrorDiagnostic.attach diag nextTerms ev = Result.ok attached ∧ r = .Err attached) := by
  unfold check.check_declaration at run
  obtain ⟨live, test, run⟩ := bind_eq_ok run
  obtain ⟨_, guard, run⟩ := bind_eq_ok run
  have dead : live = false := by cases live <;> simp_all [massert]
  refine ⟨dead ▸ test, ?_⟩
  obtain ⟨base, mark, run⟩ := bind_eq_ok run
  obtain ⟨⟨child, used, decl, limits', peak, refusal, result⟩, hl, run⟩ := bind_eq_ok run
  have attempts := worker_attempts_of_loop _ _ _ _ _ _ _ _ _ _ _ _ _ hl
  obtain ⟨hdecl, hlim⟩ := attempts.fixed
  change decl = d at hdecl
  change limits' = lim at hlim
  subst decl limits'
  obtain ⟨⟨fresh, clean, capacity, last⟩, chosen, run⟩ := bind_eq_ok run
  obtain ⟨recorded, record, run⟩ := bind_eq_ok run
  obtain ⟨verdict, hv, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  refine ⟨base, child, used, peak, refusal, result, clean, capacity, last, mark, attempts, ?_, record, ?_⟩
  · cases refusal with
    | none => exact Result.ok_injective chosen
    | some ordinary =>
      obtain ⟨⟨⟨st, size, poll⟩, after⟩, rewind, chosen⟩ := bind_eq_ok chosen
      obtain ⟨answer, ha, chosen⟩ := bind_eq_ok chosen
      cases Result.ok_injective chosen
      exact ⟨size, poll, rfl, worker_rewind_calls rewind, ha⟩
  · cases last with
    | Ok u => cases u; exact (Result.ok_injective hv).symm
    | Err e =>
      obtain ⟨diag, hd, hv⟩ := bind_eq_ok hv
      obtain ⟨attached, ha, hv⟩ := bind_eq_ok hv
      exact ⟨diag, attached, hd, ha, (Result.ok_injective hv).symm⟩

end Layered.Check
