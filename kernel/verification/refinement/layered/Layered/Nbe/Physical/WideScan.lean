import Layered.Check.Unwind
import Layered.Nbe.Physical.NodeView
import Layered.Nbe.Physical.FailureTac
import Layered.Nbe.Physical.WidePending
import Layered.Nbe.Physical.WideTable

/-! # The traversal of frozen expressions -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Layered.Nbe.Physical.ScanOK

variable {W : World} {en : nbe.Engine} {vw : nbe.View} {e root : U32}
    {p : scope_backend.PackedNode} {saved : U64} {rest : List nbe.wide.Step}

theorem visit {word : U64} (h : ScanOK W root (.Visit e :: rest) saved.val)
    (covers : WordCovers W e word.val) :
    ScanOK W root rest (saved ||| word).val := by
  rw [UScalar.val_or]
  exact h _ covers

theorem visit_bound {shifted : Option U64}
    (h : ScanOK W root (.Visit e :: rest) saved.val)
    (world : WorldMatches W en) (view : en.view = ok vw) (packed : nbe.View.impl.packed vw e = ok p)
    (kind : p.kind = .Bound) (shift : core.num.U64.checked_shl 1#u64 p.a = ok shifted) :
    ScanOK W root rest (saved ||| shifted.getD 0#u64).val := by
  obtain ⟨_, node, bound, _⟩ := world.packed _ _ _ view packed
  exact h.visit (WordCovers.checked_bound (bound kind ▸ node) shift)

private theorem not_bound {i : U32} (packed : nbe.View.impl.packed vw e = ok p) (other : p.kind ≠ .Bound)
    (decoded : nbe.View.view_node vw e = ok (.Bound i)) : False := by
  rw [nbe.View.view_node, packed, bind_ok, scope_backend.PackedNode.decode_view] at decoded
  cases kind : p.kind with
  | Bound => exact other kind
  | Lam | Pi | Let | Proj =>
    rw [kind] at decoded
    unwind decoded <;> cases Result.ok_injective decoded
  | _ => rw [kind] at decoded; cases Result.ok_injective decoded

/-- The order on the stack is the reverse of the pushes. In particular only the body
has contributed to the accumulator at the shift. -/
def children : scope_backend.NodeView → List nbe.wide.Step
  | .App a b => [.Visit b, .Visit a]
  | .Lam a b _ _ | .Pi a b _ _ => [.Visit b, .Shift b, .Visit a]
  | .Let a v b _ _ => [.Visit b, .Shift b, .Visit v, .Visit a]
  | .Proj _ _ a => [.Visit a]
  | _ => []

theorem expand {nv : scope_backend.NodeView} (h : ScanOK W root (.Visit e :: rest) saved.val)
    (world : WorldMatches W en) (view : en.view = ok vw) (packed : nbe.View.impl.packed vw e = ok p)
    (other : p.kind ≠ .Bound) (decoded : nbe.View.view_node vw e = ok nv) :
    ScanOK W root (children nv ++ .Finish e saved :: rest) 0 := by
  obtain ⟨_, node, _, app, lam, pi, letE, proj, leaf⟩ := view_node_world world view decoded
  cases nv with
  | Bound _ => exact False.elim (not_bound packed other decoded)
  | App a b => exact h.app (app a b rfl ▸ node)
  | Lam a b nm flag => exact h.binder (.inl (lam a b nm flag rfl ▸ node))
  | Pi a b nm flag => exact h.binder (.inr (pi a b nm flag rfl ▸ node))
  | Let a v b nm flag => exact h.letE (letE a v b nm flag rfl ▸ node)
  | Proj n f a => exact h.proj (n := n) (f := f) (proj n f a rfl ▸ node)
  | Free _ | «Sort» _ | Const _ _ | Nat | Str | ByteArray =>
    exact h.finish (fun i _ _ => leaf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) i)

/-- The outstanding visits, read from the newest block, consume the accumulator
and certify the root word when no visits remain. -/
def Cursor (W : World) (root : U32) (s : nbe.wide.Pending) (bits : U64) : Prop :=
  Pending.Ready s.fromBack ∧ ScanOK W root (Pending.steps s.fromBack) bits.val

variable {s s' : nbe.wide.Pending} {u u' : nbe.wide.Usage} {bits : U64}

theorem Cursor.start (W : World) (empty : s.fromBack = [])
    (push : nbe.wide.Pending.push s (.Visit root) u = ok (s', u')) :
    Cursor W root s' 0#u64 := by
  obtain ⟨ready, eq⟩ := Pending.push_spec (by simp [empty, Pending.Ready]) push
  refine ⟨ready, ?_⟩
  rw [eq, empty]
  exact ScanOK.start W root

theorem Cursor.pop {next : Option nbe.wide.Step} (h : Cursor W root s bits)
    (pop : nbe.wide.Pending.pop s u = ok (next, s', u')) :
    Pending.Ready s'.fromBack ∧
      match next with
      | none => WordCovers W root bits.val
      | some step => ScanOK W root (step :: Pending.steps s'.fromBack) bits.val := by
  obtain ⟨ready, eq⟩ := Pending.pop_spec h.1 pop
  refine ⟨ready, ?_⟩
  have scan := h.2
  rw [eq] at scan
  cases next <;> exact scan

theorem publish (h : ScanOK W root (.Finish e saved :: rest) bits.val) :
    WordCovers W e bits.val ∧ ScanOK W root rest (bits ||| saved).val := by
  rw [UScalar.val_or]
  exact h

/-- Execute the child pushes in program order. The continuation keeps the
generated final return outside the individual push specifications. -/
noncomputable def pushList {α : Type} (done : nbe.wide.Pending → nbe.wide.Usage → Result α) :
    List nbe.wide.Step → nbe.wide.Pending → nbe.wide.Usage → Result α
  | [], stack, usage => done stack usage
  | step :: todo, stack, usage => do
    let (stack', usage') ← nbe.wide.Pending.push stack step usage
    pushList done todo stack' usage'

private theorem pushList_spec {α : Type} {done : nbe.wide.Pending → nbe.wide.Usage → Result α}
    {out : α} {todo : List nbe.wide.Step} (ready : Pending.Ready s.fromBack)
    (run : pushList done todo s u = ok out) :
    ∃ stack usage, done stack usage = ok out ∧ Pending.Ready stack.fromBack ∧
      Pending.steps stack.fromBack = todo.reverse ++ Pending.steps s.fromBack := by
  induction todo generalizing s u with
  | nil => exact ⟨s, u, run, ready, rfl⟩
  | cons step todo ih =>
    rw [pushList] at run
    obtain ⟨⟨mid, usage⟩, pushed, more⟩ := bind_eq_ok run
    obtain ⟨midReady, midSteps⟩ := Pending.push_spec ready pushed
    obtain ⟨stack, final, ret, valid, eq⟩ := ih midReady more
    exact ⟨stack, final, ret, valid, by rw [eq, midSteps, List.reverse_cons, List.append_assoc]; rfl⟩

theorem expand_cursor {α : Type} {done : nbe.wide.Pending → nbe.wide.Usage → Result α}
    {out : α} {nv : scope_backend.NodeView} (ready : Pending.Ready s.fromBack)
    (h : ScanOK W root (.Visit e :: Pending.steps s.fromBack) saved.val)
    (world : WorldMatches W en) (view : en.view = ok vw) (packed : nbe.View.impl.packed vw e = ok p)
    (other : p.kind ≠ .Bound) (decoded : nbe.View.view_node vw e = ok nv)
    (finish : nbe.wide.Pending.push s (.Finish e saved) u = ok (s', u'))
    (run : pushList done (children nv).reverse s' u' = ok out) :
    ∃ stack usage, done stack usage = ok out ∧ Cursor W root stack 0#u64 := by
  obtain ⟨nextReady, eq⟩ := Pending.push_spec ready finish
  obtain ⟨stack, usage, ret, valid, steps⟩ := pushList_spec nextReady run
  refine ⟨stack, usage, ret, valid, ?_⟩
  rw [steps, List.reverse_reverse, eq]
  exact h.expand world view packed other decoded


private theorem is_bound {k : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Bound = ok true) :
    k = .Bound := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have eq := Result.ok_injective h
  cases k <;> first | rfl | exact absurd eq (by decide)

private theorem other_kind {k : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Bound = ok false) :
    k ≠ .Bound := by
  rintro rfl
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  exact absurd (Result.ok_injective h) (by decide)

variable {G : Ghost} {Δ : Ctx} {out : nbe.Engine}

theorem support (inv : Inv W G Δ en) (usage : nbe.wide.Usage) :
    EnginePost W G Δ en { en with s := { en.s with support := usage } } G :=
  inv.setSupport _ _ _ _ inv.cache.wide (.inl rfl)

theorem wide_step {r : core.result.Result Bool nbe.Fail}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (run : nbe.Engine.wide_step en = ok (r, out)) :
    EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
      ∀ f, r = .Err f → FailureIn W G Δ out f := by
  unfold nbe.Engine.wide_step at run
  cases table : en.s.wide with
  | none => simp [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at run
  | some t =>
    simp only [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0, bind_ok] at run
    obtain ⟨_, unwrapped, run⟩ := bind_eq_ok run
    cases Result.ok_injective unwrapped
    obtain ⟨⟨result, next, budget⟩, paid, run⟩ := bind_eq_ok run
    have valid := inv.cache.wide
    rw [table] at valid
    have post := inv.setSupport (some next) en.s.support en.s.speculative budget
      (valid.step paid) (.inr ⟨idle, trial⟩)
    cases result with
    | Ok =>
      cases Result.ok_injective run
      exact ⟨post, trial, fun _ h => by cases h⟩
    | Err =>
      obtain ⟨⟨_, _⟩, failed, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      refine ⟨post.trans (.of_fail post.inv failed), ?_, fun _ _ => .of_plain (fail_from_diag_plain failed)⟩
      obtain ⟨_, _, rfl⟩ := fail_engine_eq failed
      exact trial

theorem scan_step {step : nbe.wide.Step} {r : core.result.Result (Option U64) nbe.Fail}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (ready : Pending.Ready s.fromBack) (h : ScanOK W root (step :: Pending.steps s.fromBack) bits.val)
    (run : nbe.Engine.scan_step en step s bits = ok (r, out, s')) :
    EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
      match r with
      | .Err f => FailureIn W G Δ out f
      | .Ok none => True
      | .Ok (some next) => Cursor W root s' next := by
  unfold nbe.Engine.scan_step at run
  cases step with
  | Shift body =>
    obtain ⟨_, view, run⟩ := bind_eq_ok run
    obtain ⟨_, packed, run⟩ := bind_eq_ok run
    obtain ⟨_, loose, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl inv, trial, ready, h.shift (inv.world.packedLooseBound _ _ _ _ view packed loose)⟩
  | Finish e saved =>
    obtain ⟨cover, joined⟩ := publish h
    cases table : en.s.wide with
    | none => simp [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at run
    | some t =>
      simp only [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0, bind_ok] at run
      obtain ⟨_, unwrapped, run⟩ := bind_eq_ok run
      cases Result.ok_injective unwrapped
      obtain ⟨⟨result, next, usage, budget⟩, write, run⟩ := bind_eq_ok run
      have valid := inv.cache.wide
      rw [table] at valid
      have post := inv.setSupport (some next) usage en.s.speculative budget
        (valid.insert cover write) (.inr ⟨idle, trial⟩)
      cases result with
      | Ok stored =>
        cases stored with
        | false =>
          cases Result.ok_injective run
          exact ⟨post, trial, trivial⟩
        | true =>
          obtain ⟨_, merged, run⟩ := bind_eq_ok run
          cases Result.ok_injective merged
          cases Result.ok_injective run
          exact ⟨post, trial, ready, joined⟩
      | Err =>
        obtain ⟨⟨_, _⟩, failed, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        refine ⟨post.trans (.of_fail post.inv failed), ?_, .of_plain (fail_from_diag_plain failed)⟩
        obtain ⟨_, _, rfl⟩ := fail_engine_eq failed
        exact trial
  | Visit e =>
    obtain ⟨_, view, run⟩ := bind_eq_ok run
    obtain ⟨p, packed, run⟩ := bind_eq_ok run
    obtain ⟨mask, exactMask, run⟩ := bind_eq_ok run
    split at run
    · rename_i narrow
      obtain ⟨_, joined, run⟩ := bind_eq_ok run
      cases Result.ok_injective joined
      cases Result.ok_injective run
      have eq := inv.world.packedMask _ _ _ _ view packed exactMask (bne_iff_ne.mp narrow)
      exact ⟨.refl inv, trial, ready, h.visit (.of_mask eq)⟩
    obtain ⟨_, kind, run⟩ := bind_eq_ok run
    cases Result.ok_injective kind
    obtain ⟨bound, test, run⟩ := bind_eq_ok run
    cases bound with
    | true =>
      obtain ⟨_, idx, run⟩ := bind_eq_ok run
      cases Result.ok_injective idx
      obtain ⟨shifted, shift, run⟩ := bind_eq_ok run
      simp only [lift, bind_ok] at run
      cases Result.ok_injective run
      have next := h.visit_bound inv.world view packed (is_bound test) shift
      cases shifted <;> exact ⟨.refl inv, trial, ready, next⟩
    | false =>
      obtain ⟨_, borrow, run⟩ := bind_eq_ok run
      cases Result.ok_injective borrow
      obtain ⟨t, unwrap, run⟩ := bind_eq_ok run
      have table : en.s.wide = some t := by
        cases eq : en.s.wide <;> simp [eq, core.option.Option.unwrap, Result.ofOption] at unwrap
        exact congrArg some unwrap
      obtain ⟨found, read, run⟩ := bind_eq_ok run
      cases found with
      | some word =>
        obtain ⟨_, joined, run⟩ := bind_eq_ok run
        cases Result.ok_injective joined
        cases Result.ok_injective run
        have valid := inv.cache.wide
        rw [table] at valid
        exact ⟨.refl inv, trial, ready, h.visit (valid.get read)⟩
      | none =>
        obtain ⟨⟨stack, usage⟩, pushed, run⟩ := bind_eq_ok run
        obtain ⟨vw', view', run⟩ := bind_eq_ok run
        obtain ⟨nv, decoded, run⟩ := bind_eq_ok run
        have unchanged := support inv usage
        have packed' : nbe.View.impl.packed vw' e = ok p := by
          cases Result.ok_injective view
          cases Result.ok_injective view'
          exact packed
        let done := fun (st : nbe.wide.Pending) (u : nbe.wide.Usage) => ok ((core.result.Result.Ok (some 0#u64) :
          core.result.Result (Option U64) nbe.Fail), { en with s := { en.s with support := u } }, st)
        obtain ⟨_, u, ret, cursor⟩ := expand_cursor (done := done) (out := (r, out, s'))
          ready h unchanged.inv.world view' packed' (other_kind test) decoded pushed
          (by cases nv <;> exact run)
        cases Result.ok_injective ret
        exact ⟨support inv u, trial, cursor⟩

private theorem scan_loop (W : World) (G : Ghost) (Δ : Ctx) (root : U32) :
    ∀ (en : nbe.Engine) (stack : nbe.wide.Pending) (bits : U64)
      (r : core.result.Result (Option U64) nbe.Fail) (out : nbe.Engine) (last : nbe.wide.Pending),
      Inv W G Δ en → en.region = none → en.first_trial_env = nbe.NONE →
      Cursor W root stack bits → nbe.Engine.scan_word_loop en stack bits = ok (r, out, last) →
      EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
        match r with
        | .Err f => FailureIn W G Δ out f
        | .Ok none => True
        | .Ok (some mask) => WordCovers W root mask.val := by
  partial_induct nbe.Engine.scan_word_loop
  intro rec ih en stack bits r out last inv idle trial cursor run
  dsimp only at run
  obtain ⟨⟨step, tail, usage⟩, pop, run⟩ := bind_eq_ok run
  obtain ⟨ready, current⟩ := cursor.pop pop
  have popped := support inv usage
  cases step with
  | none =>
    cases Result.ok_injective run
    exact ⟨popped, trial, current⟩
  | some step =>
    obtain ⟨⟨paid, mid⟩, debit, run⟩ := bind_eq_ok run
    obtain ⟨post, trial', refusal⟩ := wide_step popped.inv idle trial debit
    have front := popped.trans post
    cases paid with
    | Err f =>
      cases Result.ok_injective run
      exact ⟨front, trial', refusal f rfl⟩
    | Ok admitted =>
      cases admitted with
      | false =>
        cases Result.ok_injective run
        exact ⟨front, trial', trivial⟩
      | true =>
        obtain ⟨⟨result, next, pending⟩, execute, run⟩ := bind_eq_ok run
        obtain ⟨advanced, trial'', detail⟩ :=
          scan_step post.inv (front.effect.idle idle) trial' ready current execute
        have throughStep := front.trans advanced
        cases result with
        | Err =>
          cases Result.ok_injective run
          exact ⟨throughStep, trial'', detail⟩
        | Ok word =>
          cases word with
          | none =>
            cases Result.ok_injective run
            exact ⟨throughStep, trial'', trivial⟩
          | some mask =>
            obtain ⟨suffix, rest⟩ :=
              ih next pending mask _ _ _ advanced.inv (throughStep.effect.idle idle) trial'' detail run
            exact ⟨throughStep.trans suffix, rest⟩

/-- A hit and a completed scan both imply coverage. An unfinished traversal still
returns a valid store, even when a split was cancelled during an insertion. -/
theorem read_word {r : core.result.Result (Option U64) nbe.Fail}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (run : nbe.Engine.read_word en root = ok (r, out)) :
    EnginePost W G Δ en out G ∧ out.first_trial_env = nbe.NONE ∧
      match r with
      | .Err f => FailureIn W G Δ out f
      | .Ok none => True
      | .Ok (some mask) => WordCovers W root mask.val := by
  unfold nbe.Engine.read_word at run
  obtain ⟨_, borrow, run⟩ := bind_eq_ok run
  cases Result.ok_injective borrow
  obtain ⟨t, unwrap, run⟩ := bind_eq_ok run
  obtain ⟨found, read, run⟩ := bind_eq_ok run
  cases found with
  | some mask =>
    cases Result.ok_injective run
    have table : en.s.wide = some t := by
      cases eq : en.s.wide <;> simp [eq, core.option.Option.unwrap, Result.ofOption] at unwrap
      exact congrArg some unwrap
    have valid := inv.cache.wide
    rw [table] at valid
    exact ⟨.refl inv, trial, valid.get read⟩
  | none =>
    obtain ⟨stack, init, run⟩ := bind_eq_ok run
    obtain ⟨⟨result, mid, last⟩, scanned, run⟩ := bind_eq_ok run
    obtain ⟨usage, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    unfold nbe.Engine.scan_word at scanned
    obtain ⟨⟨_, u⟩, push, loop⟩ := bind_eq_ok scanned
    have empty : stack.fromBack = [] := by
      unfold nbe.wide.Pending.Insts.CoreDefaultDefault.default at init
      obtain ⟨_, new, init⟩ := bind_eq_ok init
      cases Result.ok_injective new
      cases Result.ok_injective init
      rfl
    have start := support inv u
    obtain ⟨post, endTrial, done⟩ := scan_loop W G Δ root _ _ _ _ _ _ start.inv idle trial
      (Cursor.start W empty push) loop
    have released := support post.inv usage
    refine ⟨(start.trans post).trans released, endTrial, ?_⟩
    cases r with
    | Err => exact FailureIn.post released rfl done
    | Ok word => cases word <;> exact done

end Layered.Nbe.Physical.ScanOK
