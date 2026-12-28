import Layered.Nbe.Physical.WideScanReplay
import Layered.Nbe.Physical.WideKeyTwin

/-! # Wide keys agree with the sealed source on a false-poll prefix -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim Leap.Refinement.Terms

namespace Layered.Nbe.Physical.WideReplay

open WideKey

variable {q rest : Cursor pureSignature} {en out : nbe.Engine} {own : Option InputId}
  {r : core.result.Result nbe.EnvId nbe.Fail}

/-- Source helpers commute with token replacement. The evaluator supplies
these instances independently of the cursor and the state of the cache. -/
structure Token : Prop where
  scan : StepToken
  leading : ∀ tok en i e node k world ctx next n,
    nbe.Engine.wide_key_loop en i e node k world ctx = ok (next, n) →
    nbe.Engine.wide_key_loop (fixed tok en) i e node k world ctx = ok (fixed tok next, n)
  collect : ∀ tok en env mask slice result,
    nbe.Engine.collect_values_slice en env mask slice = ok result →
    nbe.Engine.collect_values_slice (fixed tok en) env mask slice = ok result
  suffix : ∀ tok en env choice next, nbe.Engine.wide_suffix en env = ok (choice, next) →
    nbe.Engine.wide_suffix (fixed tok en) env = ok (choice, fixed tok next)
  start : ∀ tok en answer next, nbe.Engine.frame_start en = ok (answer, next) →
    nbe.Engine.frame_start (fixed tok en) = ok (answer, fixed tok next)
  frame : ∀ tok en parent len subst mask offset val id next,
    nbe.Engine.sparse_frame en parent len subst mask offset val = ok (id, next) →
    nbe.Engine.sparse_frame (fixed tok en) parent len subst mask offset val = ok (id, fixed tok next)

private theorem register {env id parent : nbe.EnvId} {hash : U32}
    (run : let body := WidePoll.registerBody en env id parent hash
      body.eval body.entry q = ok ((r, out), rest)) :
    Replay q rest (∀ tok, registerSource (fixed tok en) env id parent hash = ok (r, fixed tok out)) := by
  dsimp only [WidePoll.registerBody] at run
  obtain ⟨⟨_, _⟩, borrow, h1⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, unwrap, h2⟩ := body_bind_lift_ok h1
  obtain ⟨⟨result, next, usage, budget⟩, _, call, h3⟩ := body_bind_ok h2
  obtain ⟨ret, rfl⟩ := body_lift_ok h3
  refine (remember call).map ?_
  intro write tok
  simp only [registerSource, fixed, borrow, unwrap, write tok, bind_ok, Aeneas.Std.uncurry_apply_pair]
  rcases result with (_ | _) | _
  · cases Result.ok_injective ret; rfl
  · cases Result.ok_injective ret; rfl
  · obtain ⟨⟨_, _⟩, failEq, ret⟩ := bind_eq_ok ret
    rw [failed] at failEq
    cases Result.ok_injective failEq
    cases Result.ok_injective ret
    simp only [failed, bind_ok, Aeneas.Std.uncurry_apply_pair]

private def placeToken (tok : limits.CancelToken) : Prepared → Prepared
  | .inl (mid, start, v) => .inl (fixed tok mid, start, v)
  | .inr (res, next) => .inr (res, fixed tok next)

private theorem prepare_token {n : Usize} {values : Slice nbe.V} {p : Prepared} (token : Token)
    (run : prepareBody en n values = ok p) (tok : limits.CancelToken) :
    prepareBody (fixed tok en) n values = ok (placeToken tok p) := by
  unfold prepareBody at run ⊢
  split at run
  · rename_i h
    obtain ⟨_, read, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rw [ite_eq_left h, read, bind_ok]
    rfl
  · rename_i h
    obtain ⟨⟨answer, next⟩, start, run⟩ := bind_eq_ok run
    rw [ite_eq_right h, token.start tok _ _ _ start, bind_ok]
    cases answer with
    | Err => cases Result.ok_injective run; rfl
    | Ok =>
      obtain ⟨_, extend, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      simp only [fixed, extend, bind_ok, placeToken, Aeneas.Std.uncurry_apply_pair]

private noncomputable def installSource (en : nbe.Engine) (env parent : nbe.EnvId)
    (len subst : U32) (mask : U64) (n : Usize) (values : Slice nbe.V) (hash : U32) :
    Result (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine) := do
  let place ← prepareBody en n values
  match place with
  | .inl t =>
    let (mid, start, v) := t
    let (id, after) ← nbe.Engine.sparse_frame mid parent len subst mask start v
    registerSource after env id parent hash
  | .inr p => ok p

private theorem install {env parent : nbe.EnvId} {len subst : U32} {mask : U64} {hash : U32}
    {n : Usize} {values : Slice nbe.V} (token : Token)
    (run : let body := WidePoll.installBody en env parent len subst mask n values hash
      body.eval body.entry q = ok ((r, out), rest)) :
    Replay q rest (∀ tok, installSource (fixed tok en) env parent len subst mask n values hash =
      ok (r, fixed tok out)) := by
  dsimp only [WidePoll.installBody] at run
  obtain ⟨place, stage, h1⟩ := body_bind_lift_ok run
  rcases place with ⟨mid, start, val⟩ | ans
  · obtain ⟨⟨id, after⟩, append, h2⟩ := body_bind_lift_ok h1
    refine (register h2).map ?_
    intro write tok
    rw [installSource, prepare_token token stage tok, bind_ok]
    simp only [placeToken, token.frame tok _ _ _ _ _ _ _ _ _ append, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact write tok
  · obtain ⟨ret, rfl⟩ := body_lift_ok h1
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    rw [installSource, prepare_token token stage tok, bind_ok]
    rfl

private theorem candidate_token {env parent id : nbe.EnvId} {len subst : U32}
    {mask : U64} {n : Usize} {values : Slice nbe.V}
    (run : candidateBody en env parent id len subst mask n values = ok (r, out))
    (tok : limits.CancelToken) :
    candidateBody (fixed tok en) env parent id len subst mask n values = ok (r, fixed tok out) := by
  unfold candidateBody at run ⊢
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  obtain ⟨_, index, run⟩ := bind_eq_ok run
  obtain ⟨_, eq, run⟩ := bind_eq_ok run
  simp only [fixed, cast, bind_ok, index, eq]
  iterate 4
    split at run
    case isFalse h =>
      cases Result.ok_injective run
      rw [ite_eq_right h]
    rw [ite_eq_left (by assumption)]
  obtain ⟨_, same, run⟩ := bind_eq_ok run
  rw [same, bind_ok]
  split at run <;> cases Result.ok_injective run
  · rw [ite_eq_left (by assumption)]
  · rw [ite_eq_right (by assumption)]

private theorem resolve {env parent : nbe.EnvId} {node : nbe.EnvNode} {mask : U64}
    {count : Usize} {values : Slice nbe.V} {hash : U32} {found : Option nbe.EnvId} (token : Token)
    (run : let body := WidePoll.resolve en env parent node mask count values hash found
      body.eval body.entry q = ok ((r, out), rest)) :
    Replay q rest (∀ tok, lookupBody (fixed tok en) env parent node.len node.subst mask count values hash found =
      ok (r, fixed tok out)) := by
  dsimp only [WidePoll.resolve] at run
  cases found with
  | some id =>
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    exact .pure (candidate_token ret)
  | none =>
    obtain ⟨⟨paid, next⟩, _, pay, h⟩ := body_bind_ok run
    have front := wide_step pay
    rcases paid with (_ | _) | _
    · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_neg Bool.false_ne_true).symm.trans h)
      cases Result.ok_injective ret
      refine front.map ?_
      intro eq tok
      simp only [lookupBody, eq tok, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · have tail := install (en := next) (env := env) (parent := parent) (hash := hash) (n := count)
        (values := values) (mask := mask) (len := node.len) (subst := node.subst) token
        ((body_dite_pos rfl).symm.trans h)
      refine front.join tail ?_
      intro eq done tok
      simp only [lookupBody, eq tok, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
      exact done tok
    · obtain ⟨ret, rfl⟩ := body_lift_ok h
      cases Result.ok_injective ret
      refine front.map ?_
      intro eq tok
      simp only [lookupBody, eq tok, bind_ok, Aeneas.Std.uncurry_apply_pair]

private def Clean (q rest : Cursor pureSignature) : Prop :=
  ∀ used, q = used ++ rest → AllFalsePolls used

private theorem Replay.apply {P : Prop} (h : Replay q rest P) (clean : Clean q rest) : P := by
  obtain ⟨pre, cut, replay⟩ := h
  exact replay (clean pre cut)

private theorem Replay.cut {P : Prop} {mid : Cursor pureSignature} (h : Replay q mid P)
    (tail : ∃ used, mid = used ++ rest) (clean : Clean q rest) : P ∧ Clean mid rest := by
  obtain ⟨a, rfl, replay⟩ := h
  have split : ∀ b, mid = b ++ rest → AllFalsePolls a ∧ AllFalsePolls b := by
    intro b eq
    exact allFalsePolls_append.mp (clean (a ++ b) (by rw [List.append_assoc, ← eq]))
  obtain ⟨b, eq⟩ := tail
  exact ⟨replay (split b eq).1, fun xs hxs => (split xs hxs).2⟩

private theorem bind_return {α β : Type} {v : Result α} {x : α} {k : α → Result β} {y : β}
    (value : v = ok x) (next : k x = ok y) : Aeneas.Std.bind v k = ok y := by
  rw [value, bind_ok]
  exact next

theorem wide_key {env : nbe.EnvId} {e : U32} (token : Token) (tok : limits.CancelToken)
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (clean : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : let body := Engine.wide_key en env e
      body.eval body.entry q = ok ((r, out), rest)) :
    nbe.Engine.wide_key (fixed tok en) env e = ok (r, fixed tok out) := by
  dsimp only at run
  rw [Engine.wide_key.eq_body] at run
  obtain ⟨⟨table, usage⟩, init, h1⟩ := body_bind_lift_ok run
  obtain ⟨⟨paid, first⟩, cursor, debit, h2⟩ := body_bind_ok h1
  have front := wide_step debit
  obtain ⟨paidEq, clean⟩ := front.cut (body_prefix _ _ h2) clean
  unfold nbe.Engine.wide_key
  refine bind_return init (bind_return (paidEq tok) ?_)
  cases paid with
  | Err =>
    obtain ⟨ret, rfl⟩ := body_lift_ok h2
    cases Result.ok_injective ret
    rfl
  | Ok b =>
    change (if b then _ else _) = _
    by_cases admitted : b = true
    case neg =>
      obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_neg admitted).symm.trans h2)
      cases Result.ok_injective ret
      rw [ite_eq_right admitted]
    obtain ⟨_, cast, h3⟩ := body_bind_lift_ok ((body_dite_pos admitted).symm.trans h2)
    obtain ⟨node, load, h4⟩ := body_bind_lift_ok h3
    obtain ⟨⟨same, k⟩, leading, h5⟩ := body_bind_lift_ok h4
    have eq := leading_run _ _ _ _ _ _ _ _ _ leading
    subst same
    rw [ite_eq_left admitted]
    refine bind_return cast (bind_return load (bind_return (token.leading tok _ _ _ _ _ _ _ _ _ leading) ?_))
    change (if k = 0#u32 then _ else _) = _
    by_cases zero : k = 0#u32
    · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos zero).symm.trans h5)
      cases Result.ok_injective ret
      rw [ite_eq_left zero]
    obtain ⟨⟨word, second⟩, _, compute, h6⟩ := body_bind_ok ((body_dite_neg zero).symm.trans h5)
    have well : TermStoreWF first.t.scope := terms (WidePoll.wide_step debit).1.1 wf
    have scanned := read_word token.scan well (front.legal legal) compute
    obtain ⟨wordEq, clean⟩ := scanned.cut (body_prefix _ _ h6) clean
    rw [ite_eq_right zero]
    refine bind_return (wordEq tok) ?_
    rcases word with (_ | bits) | _
    · obtain ⟨ret, rfl⟩ := body_lift_ok h6
      cases Result.ok_injective ret
      rfl
    · obtain ⟨_, shift, h7⟩ := body_bind_lift_ok h6
      obtain ⟨_, fill, h8⟩ := body_bind_lift_ok h7
      obtain ⟨mask, combine, h9⟩ := body_bind_lift_ok h8
      refine bind_return shift (bind_return fill (bind_return combine ?_))
      by_cases present : mask = node.presence
      · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos present).symm.trans h9)
        cases Result.ok_injective ret
        rw [ite_eq_left present]
      obtain ⟨⟨_, _⟩, borrow, h10⟩ := body_bind_lift_ok ((body_dite_neg present).symm.trans h9)
      obtain ⟨⟨n, _⟩, collect, h11⟩ := body_bind_lift_ok h10
      rw [ite_eq_right present]
      refine bind_return borrow (bind_return (token.collect tok _ _ _ _ _ collect) ?_)
      cases n with
      | Err =>
        obtain ⟨ret, rfl⟩ := body_lift_ok h11
        cases Result.ok_injective ret
        rfl
      | Ok count =>
        obtain ⟨⟨choice, third⟩, walk, h12⟩ := body_bind_lift_ok h11
        refine bind_return (token.suffix tok _ _ _ _ walk) ?_
        cases choice with
        | none =>
          obtain ⟨ret, rfl⟩ := body_lift_ok h12
          cases Result.ok_injective ret
          rfl
        | some parent =>
          obtain ⟨values, slice, h13⟩ := body_bind_lift_ok h12
          obtain ⟨hash, hashEq, h14⟩ := body_bind_lift_ok h13
          obtain ⟨_, shared, h15⟩ := body_bind_lift_ok h14
          obtain ⟨_, unwrap, h16⟩ := body_bind_lift_ok h15
          obtain ⟨found, lookup, h17⟩ := body_bind_lift_ok h16
          refine bind_return slice (bind_return hashEq (bind_return shared
            (bind_return unwrap (bind_return lookup ?_))))
          exact (resolve (en := third) (env := env) (parent := parent) (node := node)
            (mask := mask) (count := count) (values := values) (hash := hash) (found := found)
            token h17).apply clean tok
    · obtain ⟨ret, rfl⟩ := body_lift_ok h6
      cases Result.ok_injective ret
      rfl

end Layered.Nbe.Physical.WideReplay
