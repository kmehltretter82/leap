import Layered.Nbe.Physical.WideTableTwin

/-! # Replaying wide support operations after false cancellation polls

A poll may replace the token even when it answers false. Replay restores the
same source token at both ends of a call, preserving every other budget field. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim

namespace Layered.Nbe.Physical.WideReplay

variable {q mid rest : Cursor pureSignature} {P Q R : Prop}

def Replay (q rest : Cursor pureSignature) (P : Prop) : Prop :=
  ∃ used, q = used ++ rest ∧ (AllFalsePolls used → P)

theorem Replay.pure (p : P) : Replay q q P := ⟨[], rfl, fun _ => p⟩

theorem Replay.map (h : Replay q rest P) (f : P → Q) : Replay q rest Q := by
  obtain ⟨pre, cut, ok⟩ := h
  exact ⟨pre, cut, f ∘ ok⟩

theorem Replay.join (h : Replay q mid P) (tail : Replay mid rest Q) (f : P → Q → R) :
    Replay q rest R := by
  obtain ⟨a, rfl, front⟩ := h
  obtain ⟨b, rfl, back⟩ := tail
  exact ⟨a ++ b, (List.append_assoc ..).symm, fun h =>
    f (front (allFalsePolls_append.mp h).1) (back (allFalsePolls_append.mp h).2)⟩

abbrev reset (tok : limits.CancelToken) (b : limits.Budget) := { b with cancel := tok }

theorem check {b b' : limits.Budget} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : (Twin.Body.Kernel.limits.Budget.check_cancel b).eval
      (Twin.Body.Kernel.limits.Budget.check_cancel b).entry q = ok ((r, b'), rest)) :
    Replay q rest (r = .Ok () ∧ ∀ tok, reset tok b' = reset tok b) := by
  obtain ⟨flag, tok, ticket, cut, off, _⟩ := budget_check_cancel_poll run
  refine ⟨[⟨.cancelPoll, b.cancel, (flag, tok), ticket⟩], cut, fun clean => ?_⟩
  obtain ⟨rfl, rfl⟩ := off (clean _ (List.mem_singleton_self _) _ _ _ _ rfl)
  exact ⟨rfl, fun _ => rfl⟩

theorem sealed_check (b : limits.Budget) : limits.Budget.check_cancel b = ok (.Ok (), b) := by
  simp only [limits.Budget.check_cancel, limits.CancelToken.poll,
    core.sync.atomic.AtomicBoolAlign1U8.load.eq_source,
    core.sync.atomic.AtomicBoolAlign1U8.load.source, bind_ok, Aeneas.Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte]

private abbrev Iter := core.iter.adapters.enumerate.Enumerate (std.collections.hash.map.Iter U64 U64)
private abbrev Map := std.collections.hash.map.HashMap U64 U64 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev Branch := Array nbe.wide.Words 16#usize
private abbrev Error := error_ast.Error error.Diagnostic
private abbrev SplitArgs :=
  Iter × U64 × U64 × U32 × U32 × nbe.wide.Usage × limits.Budget × U32 × Map × Usize × Branch × Usize × U32 × U32
private abbrev SplitOut := (nbe.wide.Usage × limits.Budget × Branch) ⊕ (Error × nbe.wide.Usage × limits.Budget)

private def splitSpec (x : SplitArgs) (result : SplitOut) : Prop :=
  let (it, k, v, steps, count, u, b, shift, m, old, arr, i, i1, i2) := x
  match result with
  | .inl (usage, after, children) => ∀ tok,
    nbe.wide.Words.insert_loop0_loop0 it k v steps count u (reset tok b) shift m old arr i i1 i2 =
      ok (.inl (usage, reset tok after, children))
  | .inr _ => False

private theorem redistribute {iter : Iter} {k v : U64} {steps entries shift : U32}
    {u : nbe.wide.Usage} {b : limits.Budget} {m : Map} {live i : Usize} {children : Branch}
    {i1 i2 : U32} {out : SplitOut}
    (run : let body := wide.Words.insert_loop0_loop0 iter k v steps entries u b shift m live children i i1 i2
      body.eval body.entry q = ok (out, rest)) :
    Replay q rest (splitSpec (iter, k, v, steps, entries, u, b, shift, m, live, children, i, i1, i2) out) := by
  dsimp only at run
  rw [wide.Words.insert_loop0_loop0.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : SplitArgs) start result stop =>
    Replay start stop (splitSpec x result)) _ ?_ ()
    (iter, k, v, steps, entries, u, b, shift, m, live, children, i, i1, i2) q out rest run
  intro _ ⟨it, key, mask, paid, count, usage, budget, shift, map, old, arr, j, j1, j2⟩
    calls ih start result stop run
  dsimp only at run
  obtain ⟨⟨value, tail⟩, step, run⟩ := bind_lift_ok run
  cases value with
  | none =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    rw [nbe.wide.Words.insert_loop0_loop0.eq_def, step, bind_ok]
    rfl
  | some pair =>
    obtain ⟨idx, a, b⟩ := pair
    obtain ⟨pos, modEq, run⟩ := bind_lift_ok run
    obtain ⟨choice, cursor, poll, continuation⟩ := MBody.evalWith_bind_ok run
    have checked : Replay start cursor (match (generalizing := false) choice with
      | .inl (after, next) => next = tail ∧ ∀ tok, reset tok after = reset tok budget
      | .inr _ => False) := by
      by_cases last : pos = 31#usize
      · obtain ⟨⟨r, after⟩, _, call, reply⟩ := bind_body_ok ((evalWith_dite_pos last).symm.trans poll)
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok reply
        refine (check call).map ?_
        rintro ⟨rfl, eq⟩
        cases Result.ok_injective ret
        exact ⟨rfl, eq⟩
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg last).symm.trans poll)
        cases Result.ok_injective ret
        exact .pure ⟨rfl, fun _ => rfl⟩
    rcases choice with ⟨after, next⟩ | err
    · obtain ⟨_, route, h1⟩ := bind_lift_ok continuation
      obtain ⟨_, shr, h2⟩ := bind_lift_ok h1
      obtain ⟨_, bits, h3⟩ := bind_lift_ok h2
      obtain ⟨_, cast, h4⟩ := bind_lift_ok h3
      obtain ⟨⟨child, back⟩, index, h5⟩ := bind_lift_ok h4
      cases child with
      | Branch =>
        have bad := (MBody.evalWith_lift_ok h5).1
        simp at bad
      | Leaf =>
        obtain ⟨⟨_, _⟩, write, recur⟩ := bind_lift_ok h5
        refine checked.join (ih () _ _ _ _ (MBody.evalWith_call_ok recur)) ?_
        rintro ⟨rfl, same⟩ more
        rcases result with ⟨_, _, _⟩ | _
        · intro tok
          rw [nbe.wide.Words.insert_loop0_loop0.eq_def, step, bind_ok]
          have recEq := more tok
          rw [same] at recEq
          simp only [Aeneas.Std.uncurry_apply_pair, modEq, sealed_check, bind_ok, route, shr, bits,
            cast, index, write, ite_self]
          exact recEq
        · exact False.elim more
    · obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok continuation
      exact checked.map False.elim

private abbrev InsertArgs := (nbe.wide.Words → nbe.wide.Words) × U64 × U64 × U32 × U32 ×
  nbe.wide.Usage × limits.Budget × nbe.wide.Words × U32
private abbrev InsertOut := core.result.Result Bool Error × nbe.wide.Words × U32 × U32 ×
  nbe.wide.Usage × limits.Budget
private abbrev Choice := (U32 × nbe.wide.Usage × limits.Budget × Branch) ⊕ InsertOut

private def restore (tok : limits.CancelToken) (out : InsertOut) : InsertOut :=
  let (r, tree, paid, count, usage, budget) := out
  (r, tree, paid, count, usage, reset tok budget)

private def insertSpec (x : InsertArgs) (result : InsertOut) : Prop :=
  let (back, k, v, steps, count, u, b, node, shift) := x
  ∀ tok, nbe.wide.Words.insert_loop0 back k v steps count u (reset tok b) node shift =
    ok (restore tok result)

private noncomputable def descend (back : nbe.wide.Words → nbe.wide.Words) (key mask : U64)
    (count shift : U32) (tok : limits.CancelToken) (choice : Choice) : Result InsertOut := do
  match choice with
  | .inl t =>
    let (steps, u, b, children) := t
    let route ← nbe.wide.route key
    let offset ← lift (U64.wrapping_shr route shift)
    let low ← lift (offset &&& 15#u64)
    let index ← lift (UScalar.cast .Usize low)
    let (child, put) ← Array.index_mut_usize children index
    let next ← lift (core.num.U32.saturating_sub shift 4#u32)
    nbe.wide.Words.insert_loop0 (fun w => back (.Branch (put w))) key mask steps count u
      (reset tok b) child next
  | .inr answer => ok (restore tok answer)

theorem Replay.before (tail : Replay mid rest Q) (front : Replay q mid (Q → P)) :
    Replay q rest P := front.join tail fun f p => f p

private theorem store {k v : U64} {steps entries : U32} {u : nbe.wide.Usage} {b : limits.Budget}
    {tree : nbe.wide.Words} {out : InsertOut}
    (run : let body := wide.Words.insert tree k v steps entries u b
      body.eval body.entry q = ok (out, rest)) :
    Replay q rest (∀ tok, nbe.wide.Words.insert tree k v steps entries u (reset tok b) =
      ok (restore tok out)) := by
  dsimp only at run
  rw [wide.Words.insert.eq_body, wide.Words.insert_loop0.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : InsertArgs) start result stop =>
    Replay start stop (insertSpec x result)) _ ?_ () (id, k, v, steps, entries, u, b, tree, 60#u32) q out rest run
  intro _ ⟨back, key, mask, paid, count, usage, budget, node, shift⟩ calls ih start result stop run
  dsimp only at run
  obtain ⟨limit, admit, h1⟩ := bind_lift_ok run
  by_cases full : usage.live ≥ limit
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos full).symm.trans h1)
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_left full]
    rfl
  obtain ⟨maxEntries, cap, h2⟩ := bind_lift_ok ((evalWith_dite_neg full).symm.trans h1)
  by_cases capped : count ≥ maxEntries
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos capped).symm.trans h2)
    cases Result.ok_injective ret
    apply Replay.pure
    intro tok
    rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_right full, cap, bind_ok, ite_eq_left capped]
    rfl
  obtain ⟨choice, cursor, step, follow⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg capped).symm.trans h2)
  have tail : Replay cursor stop (∀ tok, descend back key mask count shift tok choice =
      ok (restore tok result)) := by
    rcases choice with ⟨_, _, _, arr⟩ | answer
    · obtain ⟨_, route, follow⟩ := bind_lift_ok follow
      obtain ⟨_, shr, follow⟩ := bind_lift_ok follow
      obtain ⟨_, low, follow⟩ := bind_lift_ok follow
      obtain ⟨_, cast, follow⟩ := bind_lift_ok follow
      obtain ⟨⟨_, _⟩, idx, follow⟩ := bind_lift_ok follow
      obtain ⟨_, next, follow⟩ := bind_lift_ok follow
      refine (ih () _ _ _ _ (MBody.evalWith_call_ok follow)).map ?_
      intro more tok
      simp only [descend, route, bind_ok, shr, low, cast, idx, next, Aeneas.Std.uncurry_apply_pair]
      exact more tok
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok follow
      cases Result.ok_injective ret
      exact .pure (fun _ => rfl)
  refine tail.before ?_
  cases node with
  | Branch =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    apply Replay.pure
    intro more tok
    rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_right full, cap, bind_ok, ite_eq_right capped]
    simp only [bind_ok]
    exact more tok
  | Leaf map =>
    obtain ⟨len, size, h3⟩ := bind_lift_ok step
    by_cases small : len < 512#usize
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos small).symm.trans h3)
      obtain ⟨⟨_, _⟩, write, ret⟩ := bind_eq_ok ret
      obtain ⟨_, add, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      apply Replay.pure
      intro more tok
      rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_right full, cap, bind_ok, ite_eq_right capped]
      simp only [size, bind_ok, ite_eq_left small, write, add, Aeneas.Std.uncurry_apply_pair]
      exact more tok
    obtain ⟨⟨checked, after⟩, mid, call, h4⟩ := bind_body_ok ((evalWith_dite_neg small).symm.trans h3)
    have poll := check call
    cases checked with
    | Err =>
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok h4
      exact poll.map fun h => nomatch h.1
    | Ok =>
      obtain ⟨_, total, h5⟩ := bind_lift_ok h4
      obtain ⟨left, diff, h6⟩ := bind_lift_ok h5
      by_cases short : left < 512#u32
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos short).symm.trans h6)
        obtain ⟨_, total', ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        cases Result.ok_injective (total.symm.trans total')
        refine poll.map ?_
        intro h more tok
        rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_right full, cap, bind_ok, ite_eq_right capped]
        simp only [size, bind_ok, ite_eq_right small, sealed_check, total, diff, ite_eq_left short, Aeneas.Std.uncurry_apply_pair]
        have eq := more tok
        simp only [descend, restore, h.2] at eq
        exact eq
      obtain ⟨_, add, h7⟩ := bind_lift_ok ((evalWith_dite_neg short).symm.trans h6)
      obtain ⟨_, bytes, h8⟩ := bind_lift_ok h7
      obtain ⟨_, charge, h9⟩ := bind_lift_ok h8
      obtain ⟨_, init, h10⟩ := bind_lift_ok h9
      obtain ⟨_, elems, h11⟩ := bind_lift_ok h10
      obtain ⟨_, enum, h12⟩ := bind_lift_ok h11
      obtain ⟨split, _, move, h13⟩ := bind_body_ok h12
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h13
      refine poll.join (redistribute move) ?_
      intro h moved
      rcases split with ⟨_, _, _⟩ | _
      · obtain ⟨_, len', ret⟩ := bind_eq_ok ret
        obtain ⟨_, old, ret⟩ := bind_eq_ok ret
        obtain ⟨_, sub, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        cases Result.ok_injective (size.symm.trans len')
        intro more tok
        have recEq := moved tok
        rw [h.2] at recEq
        rw [nbe.wide.Words.insert_loop0.eq_def, admit, bind_ok, ite_eq_right full, cap, bind_ok, ite_eq_right capped]
        simp only [size, bind_ok, ite_eq_right small, sealed_check, total, diff, ite_eq_right short, add, bytes,
          charge, init, elems, enum, recEq, old, sub, Aeneas.Std.uncurry_apply_pair]
        exact more tok
      · exact False.elim moved

variable {t t' : nbe.wide.WideReads} {u u' : nbe.wide.Usage} {b b' : limits.Budget}
  {r : core.result.Result Bool Error}

theorem insert {e : U32} {mask : U64}
    (run : let body := wide.WideReads.insert t e mask u b
      body.eval body.entry q = ok ((r, t', u', b'), rest)) :
    Replay q rest (∀ tok, nbe.wide.WideReads.insert t e mask u (reset tok b) =
      ok (r, t', u', reset tok b')) := by
  dsimp only at run
  rw [wide.WideReads.insert.eq_body] at run
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, write, done⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok done
  cases Result.ok_injective ret
  refine (store write).map ?_
  intro eq tok
  rw [nbe.wide.WideReads.insert, cast, bind_ok, eq tok, bind_ok]
  rfl

theorem remember {parent f : nbe.EnvId} {hash : U32}
    (run : let body := wide.WideReads.remember_frame t parent hash f u b
      body.eval body.entry q = ok ((r, t', u', b'), rest)) :
    Replay q rest (∀ tok, nbe.wide.WideReads.remember_frame t parent hash f u (reset tok b) =
      ok (r, t', u', reset tok b')) := by
  dsimp only at run
  rw [wide.WideReads.remember_frame.eq_body] at run
  obtain ⟨_, pack, run⟩ := body_bind_lift_ok run
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, write, done⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok done
  cases Result.ok_injective ret
  refine (store write).map ?_
  intro eq tok
  rw [nbe.wide.WideReads.remember_frame, pack, bind_ok, cast, bind_ok, eq tok, bind_ok]
  rfl

end Layered.Nbe.Physical.WideReplay
