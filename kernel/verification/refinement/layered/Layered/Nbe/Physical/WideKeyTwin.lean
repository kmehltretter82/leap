import Layered.Nbe.Physical.WideSuffixTwin
import Layered.Nbe.Physical.WideKey
import Layered.Nbe.Physical.WideScanTwin

/-! # The wide key on a host cursor

Registration follows the append. If the index declines a write or the host interrupts a
split, the append still extends the store and has its own ghost origin. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe

namespace Layered.Nbe.Physical.WidePoll

open WideKey

private abbrev Key := core.result.Result nbe.EnvId nbe.Fail
private abbrev Answer := Key × nbe.Engine
variable {q rest : Cursor pureSignature} {en out : nbe.Engine} {r : Key}

noncomputable def registerBody (en : nbe.Engine) (env id parent : nbe.EnvId) (hash : U32) :
    Body pureSignature Answer :=
  (Body.lift (core.option.Option.as_mut en.s.wide)).bind fun a =>
  (Body.lift (core.option.Option.unwrapMut0T0 a.1)).bind fun b =>
  (wide.WideReads.remember_frame b.1 parent hash id en.s.support en.budget).bind fun c =>
  Body.lift (let (result, updated, usage, budget) := c
    let next := { en with s := { en.s with wide := a.2 (b.2 updated), support := usage }, budget }
    match result with
    | .Ok stored =>
      if stored then ok (core.result.Result.Ok id, next) else ok (core.result.Result.Ok env, next)
    | .Err err => do
      let (f, failed) ← nbe.Engine.fail
        (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic) next err
      ok (core.result.Result.Err f, failed))

private def Registered (en out : nbe.Engine) (env id : nbe.EnvId) (r : Key) : Prop :=
  ∀ {W G Δ σ e mask}, Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
    EnvRep (EngineRd en) env σ → WideFrameEntry G (EngineRd en) id →
    EnvRep (EngineRd en) id (wideWindow σ mask) → WordCovers W e mask →
    UsableBy (G.handles.env env) (G.handles.env id) → FastKeyOk W G Δ en env e σ r out

private theorem register {env id parent : nbe.EnvId} {hash : U32}
    (run : let body := registerBody en env id parent hash
      body.eval body.entry q = ok ((r, out), rest)) :
    Trace q rest en out r ∧ Registered en out env id r := by
  dsimp only [registerBody] at run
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
    obtain ⟨trace, valid⟩ := remember call
    have post {W G Δ} (inv : Inv W G Δ en) (idle : en.region = none)
        (trial : en.first_trial_env = nbe.NONE) (entry : WideFrameEntry G (EngineRd en) id) :=
      inv.setSupport (some next) usage en.s.speculative budget
        (valid (table ▸ inv.cache.wide) entry) (.inr ⟨idle, trial⟩)
    cases result with
    | Err =>
      obtain ⟨⟨_, _⟩, failed, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have canceled := Trace.fail (α := nbe.EnvId) failed trace
      refine ⟨canceled, ?_⟩
      intro W G Δ σ e mask inv idle trial source entry read cover use
      have front := post inv idle trial entry
      exact ⟨G, front.trans (.of_fail front.inv failed), FailureIn.of_plain (fail_from_diag_plain failed)⟩
    | Ok stored =>
      cases stored with
      | false =>
        cases Result.ok_injective ret
        refine ⟨⟨rfl, trace, rfl⟩, ?_⟩
        intro W G Δ σ e mask inv idle trial source entry read cover use
        exact unchanged (post inv idle trial entry) source
      | true =>
        cases Result.ok_injective ret
        refine ⟨⟨rfl, trace, rfl⟩, ?_⟩
        intro W G Δ σ e mask inv idle trial source entry read cover use
        have front := post inv idle trial entry
        exact projected front (read.mono front.ext) cover use

/-- Exhaustion of the ordinary frame vector is possible after a false prefix.
It has its own diagnostic and cannot mask a true cancellation poll. -/
def KeyTrace (q rest : Cursor pureSignature) (en out : nbe.Engine) (r : Key) : Prop :=
  Trace q rest en out r ∨
    (fields out = fields en ∧ Passed q rest ∧ ∃ f d, r = .Err f ∧
      limits.exceeded .FrameStore = ok (.Unsupported d) ∧ out.failure = some (.Error (.Unsupported d)))

theorem KeyTrace.prepend {mid : Cursor pureSignature} {next : nbe.Engine}
    (tail : KeyTrace mid rest next out r) (same : fields next = fields en)
    (front : Passed q mid ∧ next.failure = en.failure) : KeyTrace q rest en out r := by
  rcases tail with h | ⟨eq, passed, err⟩
  · exact .inl (h.prepend same front)
  · exact .inr ⟨eq.trans same, front.1.trans passed, err⟩

private theorem prepare_fields {n : Usize} {values : Slice nbe.V} {place : Prepared}
    (run : prepareBody en n values = ok place) :
    match place with
    | .inl (next, _, _) => fields next = fields en ∧ next.failure = en.failure
    | .inr (answer, next) => KeyTrace q q en next answer := by
  unfold prepareBody at run
  split at run
  · obtain ⟨_, _, ret⟩ := bind_eq_ok run
    cases Result.ok_injective ret
    exact ⟨rfl, rfl⟩
  obtain ⟨⟨answer, next⟩, start, ret⟩ := bind_eq_ok run
  unfold nbe.Engine.frame_start at start
  obtain ⟨pos, _, more⟩ := bind_eq_ok start
  cases pos with
  | some =>
    cases Result.ok_injective more
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨rfl, rfl⟩
  | none =>
    obtain ⟨⟨err, budget⟩, refuse, h1⟩ := bind_eq_ok more
    obtain ⟨⟨_, _⟩, failed, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
    cases Result.ok_injective ret
    unfold limits.Budget.exhaust_frames at refuse
    obtain ⟨_, diag, finish⟩ := bind_eq_ok refuse
    cases Result.ok_injective finish
    have saved := diag
    unfold limits.exceeded at diag
    obtain ⟨_, _, done⟩ := bind_eq_ok diag
    cases Result.ok_injective done
    obtain ⟨f, eq, rfl⟩ := fail_engine_eq failed
    change ok (nbe.Failure.Error _) = ok f at eq
    cases Result.ok_injective eq
    exact .inr ⟨rfl, .refl _, _, _, rfl, saved, rfl⟩

noncomputable def installBody (en : nbe.Engine) (env parent : nbe.EnvId)
    (len subst : U32) (mask : U64) (n : Usize) (values : Slice nbe.V) (hash : U32) :
    Body pureSignature Answer :=
  (Body.lift (prepareBody en n values)).bind fun place =>
    Sum.casesOn place (fun t =>
      (Body.lift (nbe.Engine.sparse_frame t.1 parent len subst mask t.2.1 t.2.2)).bind fun a =>
        registerBody a.2 env a.1 parent hash) (fun result => Body.lift (ok result))

private theorem install {env parent : nbe.EnvId}
    {len subst : U32} {mask : U64} {hash : U32}
    {n : Usize} {values : Slice nbe.V}
    (run : let body := installBody en env parent len subst mask n values hash
      body.eval body.entry q = ok ((r, out), rest)) :
    KeyTrace q rest en out r ∧
    ∀ {W G Δ σ τ e},
    Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
    EnvRep (EngineRd en) env σ → (G.handles.env env).Allows Δ →
    (EngineRd en).SubstOptReads subst σ.substOpt →
    len.val = σ.cells.length → 64 < len.val →
    EnvRep (EngineRd en) parent τ → τ.cells = σ.cells.drop 64 →
    UsableBy (G.handles.env env) (G.handles.env parent) →
    WordCovers W e mask.val → values.val.length = n.val →
    ∀ size : values.val.length = (maskIndices 64 mask.val).length,
    (∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk)) →
    FastKeyOk W G Δ en env e σ r out := by
  dsimp only [installBody] at run
  obtain ⟨place, stage, h1⟩ := body_bind_lift_ok run
  have info := prepare_fields (q := q) stage
  cases place with
  | inr p =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h1
    cases Result.ok_injective ret
    refine ⟨info, ?_⟩
    intro W G Δ σ τ e inv idle trial read allow sub len wide par tail suffix cover count size cells
    obtain ⟨post, f, rfl, failed⟩ := prepare inv count stage
    exact ⟨G, post, failed⟩
  | inl p =>
    rcases p with ⟨mid, start, val⟩
    obtain ⟨⟨id, after⟩, append, h2⟩ := body_bind_lift_ok h1
    obtain ⟨trace, valid⟩ := register h2
    constructor
    · unfold nbe.Engine.sparse_frame at append
      iterate 4 obtain ⟨_, _, append⟩ := bind_eq_ok append
      cases Result.ok_injective append
      exact .inl (trace.prepend info.1 ⟨.refl _, info.2⟩)
    intro W G Δ σ τ e inv idle trial read allow sub len wide par tail suffix cover count size cells
    exact installThen inv idle trial read allow sub len wide par tail suffix count size cells stage append
      (fun inv idle trial src entry rep allowed => valid inv idle trial src entry rep cover allowed)

noncomputable def resolve (en : nbe.Engine) (env parent : nbe.EnvId)
    (node : nbe.EnvNode) (mask : U64) (count : Usize) (values : Slice nbe.V) (hash : U32)
    (found : Option nbe.EnvId) : Body pureSignature Answer :=
  Option.casesOn found
    ((Engine.wide_step en).bind fun a =>
      core.result.Result.casesOn a.1
        (fun ready => if _ : ready = true then
          installBody a.2 env parent node.len node.subst mask count values hash
        else Body.lift (ok (core.result.Result.Ok env, a.2)))
        (fun f => Body.lift (ok (core.result.Result.Err f, a.2))))
    (fun id => Body.lift (candidateBody en env parent id node.len node.subst mask count values))

private theorem resolve_trace {env parent : nbe.EnvId} {node : nbe.EnvNode} {mask : U64}
    {count : Usize} {values : Slice nbe.V} {hash : U32} {found : Option nbe.EnvId}
    (run : let body := resolve en env parent node mask count values hash found
      body.eval body.entry q = ok ((r, out), rest)) :
    KeyTrace q rest en out r := by
  dsimp only [resolve] at run
  cases found with
  | some id =>
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    unfold candidateBody at ret
    iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    iterate 4
      split at ret
      case isFalse =>
        cases Result.ok_injective ret
        exact .inl ⟨rfl, .refl _, rfl⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret <;> cases Result.ok_injective ret <;> exact .inl ⟨rfl, .refl _, rfl⟩
  | none =>
    obtain ⟨⟨okToWrite, fourth⟩, _, pay, h18⟩ := body_bind_ok run
    have final := (wide_step pay).1
    cases okToWrite with
    | Err =>
      obtain ⟨ret, rfl⟩ := body_lift_ok h18
      cases Result.ok_injective ret
      exact .inl ⟨final.1, final.2⟩
    | Ok ready =>
      refine KeyTrace.prepend (next := fourth) ?_ final.1 final.2
      by_cases allowed : ready = true
      · exact (install (en := fourth) (env := env) (parent := parent) (hash := hash) (n := count)
          (values := values) (mask := mask) (len := node.len) (subst := node.subst)
          ((body_dite_pos allowed).symm.trans h18)).1
      obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_neg allowed).symm.trans h18)
      cases Result.ok_injective ret
      exact .inl ⟨rfl, .refl _, rfl⟩
theorem key_trace {env : nbe.EnvId} {e : U32}
    (run : let body := Engine.wide_key en env e
      body.eval body.entry q = ok ((r, out), rest)) :
    KeyTrace q rest en out r := by
  dsimp only at run
  rw [Engine.wide_key.eq_body] at run
  obtain ⟨⟨table, usage⟩, _, h1⟩ := body_bind_lift_ok run
  obtain ⟨⟨paid, first⟩, cursor, debit, h2⟩ := body_bind_ok h1
  have front := (wide_step debit).1
  cases paid with
  | Err =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h2
    cases Result.ok_injective ret
    exact .inl ⟨front.1, front.2⟩
  | Ok b =>
    refine KeyTrace.prepend (next := first) ?_ front.1 front.2
    by_cases admitted : b = true
    case neg =>
      obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_neg admitted).symm.trans h2)
      cases Result.ok_injective ret
      exact .inl ⟨rfl, .refl _, rfl⟩
    obtain ⟨_, _, h3⟩ := body_bind_lift_ok ((body_dite_pos admitted).symm.trans h2)
    obtain ⟨node, _, h4⟩ := body_bind_lift_ok h3
    obtain ⟨⟨same, k⟩, leading, h5⟩ := body_bind_lift_ok h4
    have eq := leading_run _ _ _ _ _ _ _ _ _ leading
    subst same
    by_cases zero : k = 0#u32
    · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos zero).symm.trans h5)
      cases Result.ok_injective ret
      exact .inl ⟨rfl, .refl _, rfl⟩
    obtain ⟨⟨word, second⟩, _, compute, h6⟩ := body_bind_ok ((body_dite_neg zero).symm.trans h5)
    have scanned := (read_word none compute).1
    cases word with
    | Err =>
      obtain ⟨ret, rfl⟩ := body_lift_ok h6
      cases Result.ok_injective ret
      exact .inl ⟨scanned.1, scanned.2⟩
    | Ok value =>
      refine KeyTrace.prepend (next := second) ?_ scanned.1 scanned.2
      cases value with
      | none =>
        obtain ⟨ret, rfl⟩ := body_lift_ok h6
        cases Result.ok_injective ret
        exact .inl ⟨rfl, .refl _, rfl⟩
      | some bits =>
        obtain ⟨_, _, h7⟩ := body_bind_lift_ok h6
        obtain ⟨_, _, h8⟩ := body_bind_lift_ok h7
        obtain ⟨mask, _, h9⟩ := body_bind_lift_ok h8
        by_cases present : mask = node.presence
        · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos present).symm.trans h9)
          cases Result.ok_injective ret
          exact .inl ⟨rfl, .refl _, rfl⟩
        obtain ⟨_, _, h10⟩ := body_bind_lift_ok ((body_dite_neg present).symm.trans h9)
        obtain ⟨⟨n, _⟩, _, h11⟩ := body_bind_lift_ok h10
        cases n with
        | Err =>
          obtain ⟨ret, rfl⟩ := body_lift_ok h11
          cases Result.ok_injective ret
          exact .inl ⟨rfl, .refl _, rfl⟩
        | Ok count =>
          obtain ⟨⟨choice, third⟩, walk, h12⟩ := body_bind_lift_ok h11
          have same := suffix_fields walk
          refine KeyTrace.prepend (next := third) ?_ same.1 ⟨.refl _, same.2⟩
          cases choice with
          | none =>
            obtain ⟨ret, rfl⟩ := body_lift_ok h12
            cases Result.ok_injective ret
            exact .inl ⟨rfl, .refl _, rfl⟩
          | some parent =>
            obtain ⟨values, _, h13⟩ := body_bind_lift_ok h12
            obtain ⟨hash, _, h14⟩ := body_bind_lift_ok h13
            obtain ⟨_, _, h15⟩ := body_bind_lift_ok h14
            obtain ⟨_, _, h16⟩ := body_bind_lift_ok h15
            obtain ⟨found, _, h17⟩ := body_bind_lift_ok h16
            exact resolve_trace (en := third) (env := env) (parent := parent) (node := node)
              (mask := mask) (count := count) (values := values) (hash := hash) (found := found) h17

private theorem resolve_ok {W G Δ} {env parent : nbe.EnvId} {σ τ : CEnv} {e : U32}
    {node : nbe.EnvNode} {mask : U64} {hash : U32} {n : Usize} {values : Slice nbe.V}
    {found : Option nbe.EnvId} {table : nbe.wide.WideReads}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (sub : (EngineRd en).SubstOptReads node.subst σ.substOpt)
    (length : node.len.val = σ.cells.length) (wide : 64 < σ.cells.length)
    (par : EnvRep (EngineRd en) parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env env) (G.handles.env parent))
    (cover : WordCovers W e mask.val) (count : values.val.length = n.val)
    (size : values.val.length = (maskIndices 64 mask.val).length)
    (cells : ∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk))
    (tableEq : en.s.wide = some table) (lookup : table.frame parent hash = ok found)
    (run : let body := resolve en env parent node mask n values hash found
      body.eval body.entry q = ok ((r, out), rest)) :
    FastKeyOk W G Δ en env e σ r out := by
  dsimp only [resolve] at run
  cases found with
  | some id =>
    have valid := inv.cache.wide
    rw [tableEq] at valid
    exact candidate inv (valid.frame lookup) read allow sub length par tail suffix cover count size cells
      (body_lift_ok run).1
  | none =>
    obtain ⟨⟨paid, next⟩, _, pay, h1⟩ := body_bind_ok run
    obtain ⟨post, same, detail⟩ := (wide_step pay).2 inv idle trial
    cases paid with
    | Err =>
      cases Result.ok_injective (body_lift_ok h1).1
      exact ⟨G, post, detail⟩
    | Ok b =>
      by_cases admitted : b = true
      case neg =>
        cases Result.ok_injective (body_lift_ok ((body_dite_neg admitted).symm.trans h1)).1
        exact unchanged post read
      refine previous post read ?_
      exact (install (en := next) (env := env) (parent := parent) (hash := hash) (n := n)
        (values := values) (mask := mask) (len := node.len) (subst := node.subst)
        ((body_dite_pos admitted).symm.trans h1)).2 post.inv (post.effect.idle idle) same
        (read.mono post.ext) allow (post.ext.substOpt sub) length (length.symm ▸ wide)
        (par.mono post.ext) tail suffix cover count size (fun k hk => EnvHasCell.mono post.ext (cells k hk))

theorem wide_key {own : Option InputId} {W G Δ} {env : nbe.EnvId} {σ : CEnv} {e : U32}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (wide : 64 < σ.cells.length) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Engine.wide_key en env e
      body.eval body.entry q = ok ((r, out), rest)) :
    FastKeyOk W G Δ en env e σ r out := by
  dsimp only at run
  rw [Engine.wide_key.eq_body] at run
  obtain ⟨⟨table, usage⟩, init, h1⟩ := body_bind_lift_ok run
  have valid : WideCacheOK W G (EngineRd en) table := by
    split at init
    · obtain ⟨⟨_, _⟩, new, ret⟩ := bind_eq_ok init
      cases Result.ok_injective ret
      exact WideCacheOK.fresh new
    · cases Result.ok_injective init
      exact inv.cache.wide
  have start := inv.setSupport table usage true en.budget valid (.inr ⟨idle, trial⟩)
  obtain ⟨⟨paid, first⟩, cursor, debit, h2⟩ := body_bind_ok h1
  obtain ⟨trace, validStep⟩ := wide_step debit
  obtain ⟨post, trial1, failed⟩ := validStep start.inv idle trial
  have front := start.trans post
  cases paid with
  | Err =>
    cases Result.ok_injective (body_lift_ok h2).1
    exact ⟨G, front, failed⟩
  | Ok b =>
    by_cases admitted : b = true
    case neg =>
      cases Result.ok_injective (body_lift_ok ((body_dite_neg admitted).symm.trans h2)).1
      exact unchanged front read
    obtain ⟨_, cast, h3⟩ := body_bind_lift_ok ((body_dite_pos admitted).symm.trans h2)
    cases Result.ok_injective cast
    obtain ⟨node, load, h4⟩ := body_bind_lift_ok h3
    have atId := WideSuffix.current_node (en := first) (id := env) load
    obtain ⟨⟨same, k⟩, leading, h5⟩ := body_bind_lift_ok h4
    have eq := leading_run _ _ _ _ _ _ _ _ _ leading
    subst same
    by_cases zero : k = 0#u32
    · cases Result.ok_injective (body_lift_ok ((body_dite_pos zero).symm.trans h5)).1
      exact unchanged front read
    obtain ⟨⟨word, second⟩, _, compute, h6⟩ := body_bind_ok ((body_dite_neg zero).symm.trans h5)
    obtain ⟨scanned, trial2, result⟩ := (read_word own compute).2 (trace.2.1.legal legal)
      front.inv (front.effect.idle idle) trial1
    have before := front.trans scanned
    cases word with
    | Err =>
      cases Result.ok_injective (body_lift_ok h6).1
      exact ⟨G, before, result⟩
    | Ok value =>
      cases value with
      | none =>
        cases Result.ok_injective (body_lift_ok h6).1
        exact unchanged before read
      | some bits =>
        obtain ⟨_, _, h7⟩ := body_bind_lift_ok h6
        obtain ⟨_, _, h8⟩ := body_bind_lift_ok h7
        obtain ⟨mask, combine, h9⟩ := body_bind_lift_ok h8
        have cover : WordCovers W e mask.val := by
          cases Result.ok_injective combine
          rw [UScalar.val_or]
          exact WordCovers.or_right result
        by_cases present : mask = node.presence
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos present).symm.trans h9)).1
          exact unchanged before read
        obtain ⟨_, borrow, h10⟩ := body_bind_lift_ok ((body_dite_neg present).symm.trans h9)
        cases Result.ok_injective borrow
        obtain ⟨⟨n, _⟩, collect, h11⟩ := body_bind_lift_ok h10
        cases n with
        | Err =>
          cases Result.ok_injective (body_lift_ok h11).1
          exact unchanged before read
        | Ok count =>
          obtain ⟨⟨choice, third⟩, walk, h12⟩ := body_bind_lift_ok h11
          obtain ⟨H, moved, trial3, parents⟩ :=
            WideSuffix.suffix before.inv (read.mono before.ext) allow walk
          have full := before.trans moved
          cases choice with
          | none =>
            cases Result.ok_injective (body_lift_ok h12).1
            exact unchanged full read
          | some parent =>
            obtain ⟨τ, par, tail, suffix⟩ := parents parent rfl
            obtain ⟨values, slice, h13⟩ := body_bind_lift_ok h12
            obtain ⟨sub, len, countEq, size, cells⟩ := captured before.inv (read.mono before.ext)
              wide (scanned.ext.envs _ _ atId) collect slice
            obtain ⟨hash, _, h14⟩ := body_bind_lift_ok h13
            obtain ⟨_, shared, h15⟩ := body_bind_lift_ok h14
            cases Result.ok_injective shared
            obtain ⟨t, unwrap, h16⟩ := body_bind_lift_ok h15
            have tableEq : third.s.wide = some t := by
              cases eq : third.s.wide <;> simp [eq, core.option.Option.unwrap, Result.ofOption] at unwrap
              exact congrArg some unwrap
            obtain ⟨found, lookup, h17⟩ := body_bind_lift_ok h16
            have origin := full.ghost.envOrigin read
            rw [← origin] at suffix allow
            refine previous full read ?_
            exact resolve_ok (node := node) (mask := mask) full.inv (full.effect.idle idle) (trial3.trans trial2)
              (read.mono full.ext) allow (moved.ext.substOpt sub) len wide par tail suffix cover countEq
              size (fun k hk => EnvHasCell.mono moved.ext (cells k hk)) tableEq lookup h17

end Layered.Nbe.Physical.WidePoll
