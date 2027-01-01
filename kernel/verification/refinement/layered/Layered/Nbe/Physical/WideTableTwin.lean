import Layered.Nbe.Physical.WidePoll
import Layered.Nbe.Physical.WideTable
import LeapRefinement.Host.Twin.Bodies.L004_8

/-! # Wide support tables under host cancellation

The branch under construction is private until redistribution finishes.
Only a completed split can expose its children to a later descent. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Host.Twin.Body.Kernel.nbe

namespace Layered.Nbe.Physical.WidePoll

private abbrev Iter := core.iter.adapters.enumerate.Enumerate (std.collections.hash.map.Iter U64 U64)
private abbrev Map := std.collections.hash.map.HashMap U64 U64 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev Branch := Array nbe.wide.Words 16#usize
private abbrev Error := error_ast.Error error.Diagnostic
private abbrev SplitArgs :=
  Iter × U64 × U64 × U32 × U32 × nbe.wide.Usage × limits.Budget × U32 × Map × Usize × Branch × Usize × U32 × U32
private abbrev SplitOut := (nbe.wide.Usage × limits.Budget × Branch) ⊕ (Error × nbe.wide.Usage × limits.Budget)

private def SplitPost (P : U64 → U64 → Prop) (q rest : Cursor pureSignature) : SplitOut → Prop
  | .inl (_, _, children) => Passed q rest ∧ WordsOK P (.Branch children)
  | .inr (err, _, b) => Stopped q rest b err

variable {P : U64 → U64 → Prop} {q rest : Cursor pureSignature}

private theorem redistribute {iter : Iter} {k v : U64} {steps entries shift : U32}
    {u : nbe.wide.Usage} {b : limits.Budget} {m : Map} {live i : Usize} {children : Branch}
    {i1 i2 : U32} {out : SplitOut}
    (items : ∀ a b, (a, b) ∈ iter.iter.remaining → P a b) (valid : WordsOK P (.Branch children))
    (run : let body := wide.Words.insert_loop0_loop0 iter k v steps entries u b shift m live children i i1 i2
      body.eval body.entry q = ok (out, rest)) :
    SplitPost P q rest out := by
  dsimp only at run
  rw [wide.Words.insert_loop0_loop0.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : SplitArgs) start result stop =>
    (∀ a b, (a, b) ∈ x.1.iter.remaining → P a b) →
    WordsOK P (.Branch x.2.2.2.2.2.2.2.2.2.2.1) → SplitPost P start stop result)
    _ ?_ () (iter, k, v, steps, entries, u, b, shift, m, live, children, i, i1, i2) q out rest run items valid
  intro _ ⟨it, key, mask, steps, entries, usage, budget, shift, map, old, arr, i, i1, i2⟩
    calls ih start result stop run items valid
  dsimp only at run items valid
  obtain ⟨⟨value, tail⟩, step, run⟩ := bind_lift_ok run
  cases value with
  | none =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact ⟨.refl _, valid⟩
  | some pair =>
    obtain ⟨idx, a, b⟩ := pair
    obtain ⟨item, remaining⟩ := WordsOK.next items step
    obtain ⟨pos, _, run⟩ := bind_lift_ok run
    obtain ⟨choice, mid, poll, continuation⟩ := MBody.evalWith_bind_ok run
    have checked : match (generalizing := false) choice with
      | .inl (_, next) => Passed start mid ∧ next = tail
      | .inr (err, _, after) => Stopped start mid after err := by
      by_cases last : pos = 31#usize
      · obtain ⟨⟨r, after⟩, _, call, reply⟩ := bind_body_ok ((evalWith_dite_pos last).symm.trans poll)
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok reply
        have h := check call
        cases r with
        | Ok => cases Result.ok_injective ret; exact ⟨h, rfl⟩
        | Err => cases Result.ok_injective ret; exact h
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg last).symm.trans poll)
        cases Result.ok_injective ret
        exact ⟨.refl _, rfl⟩
    rcases choice with ⟨after, next⟩ | ⟨err, discarded, after⟩
    · obtain ⟨front, rfl⟩ := checked
      obtain ⟨_, _, h1⟩ := bind_lift_ok continuation
      obtain ⟨_, _, h2⟩ := bind_lift_ok h1
      obtain ⟨_, _, h3⟩ := bind_lift_ok h2
      obtain ⟨_, _, h4⟩ := bind_lift_ok h3
      obtain ⟨⟨child, back⟩, index, h5⟩ := bind_lift_ok h4
      obtain ⟨sub, plug⟩ := valid.update index
      cases child with
      | Branch =>
        have bad := (MBody.evalWith_lift_ok h5).1
        simp at bad
      | Leaf =>
        obtain ⟨⟨_, _⟩, write, recur⟩ := bind_lift_ok h5
        have more := ih () _ _ _ _ (MBody.evalWith_call_ok recur) remaining (plug _ (sub.put item write))
        rcases result with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · exact ⟨front.trans more.1, more.2⟩
        · exact front.stop more
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok continuation
      cases Result.ok_injective ret
      exact checked

private abbrev InsertArgs := (nbe.wide.Words → nbe.wide.Words) × U64 × U64 × U32 × U32 ×
  nbe.wide.Usage × limits.Budget × nbe.wide.Words × U32
private abbrev InsertOut := core.result.Result Bool Error × nbe.wide.Words × U32 × U32 ×
  nbe.wide.Usage × limits.Budget

private def InsertPost (P : U64 → U64 → Prop) (q rest : Cursor pureSignature) (out : InsertOut) : Prop :=
  WordsOK P out.2.1 ∧ Outcome q rest out.2.2.2.2.2 out.1

theorem store {k v : U64} {steps entries : U32} {u : nbe.wide.Usage} {b : limits.Budget}
    {tree : nbe.wide.Words} {out : InsertOut}
    (valid : WordsOK P tree) (item : P k v)
    (run : let body := wide.Words.insert tree k v steps entries u b
      body.eval body.entry q = ok (out, rest)) :
    InsertPost P q rest out := by
  dsimp only at run
  rw [wide.Words.insert.eq_body, wide.Words.insert_loop0.eq_body] at run
  refine Body.mutual_spec (spec := fun (_ : Unit) (x : InsertArgs) start result stop =>
    let (back, key, mask, _, _, _, _, node, _) := x
    (∀ next, WordsOK P next → WordsOK P (back next)) → WordsOK P node →
      P key mask → InsertPost P start stop result)
    _ ?_ () (id, k, v, steps, entries, u, b, tree, 60#u32) q out rest run (fun _ h => h) valid item
  intro _ ⟨back, key, mask, paid, count, usage, budget, node, shift⟩ calls ih start result stop
    run plug current value
  dsimp only at run
  obtain ⟨limit, _, h1⟩ := bind_lift_ok run
  by_cases full : usage.live ≥ limit
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos full).symm.trans h1)
    cases Result.ok_injective ret
    exact ⟨plug _ current, Passed.refl _⟩
  obtain ⟨maxEntries, _, h2⟩ := bind_lift_ok ((evalWith_dite_neg full).symm.trans h1)
  by_cases capped : count ≥ maxEntries
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos capped).symm.trans h2)
    cases Result.ok_injective ret
    exact ⟨plug _ current, Passed.refl _⟩
  obtain ⟨choice, mid, step, descend⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg capped).symm.trans h2)
  have safe : match (generalizing := false) choice with
    | .inl (_, _, _, arr) => Passed start mid ∧ WordsOK P (.Branch arr)
    | .inr answer => InsertPost P start mid answer := by
    cases node with
    | Branch =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      exact ⟨.refl _, current⟩
    | Leaf map =>
      obtain ⟨len, _, h3⟩ := bind_lift_ok step
      by_cases small : len < 512#usize
      · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos small).symm.trans h3)
        obtain ⟨⟨_, _⟩, write, ret⟩ := bind_eq_ok ret
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact ⟨plug _ (current.put value write), Passed.refl _⟩
      obtain ⟨⟨checked, after⟩, cursor, call, h4⟩ := bind_body_ok ((evalWith_dite_neg small).symm.trans h3)
      have poll := check call
      cases checked with
      | Err =>
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h4
        cases Result.ok_injective ret
        exact ⟨plug _ current, poll⟩
      | Ok =>
        change Passed start cursor at poll
        obtain ⟨_, _, h5⟩ := bind_lift_ok h4
        obtain ⟨left, _, h6⟩ := bind_lift_ok h5
        by_cases short : left < 512#u32
        · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos short).symm.trans h6)
          obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          exact ⟨plug _ current, poll⟩
        obtain ⟨_, _, h7⟩ := bind_lift_ok ((evalWith_dite_neg short).symm.trans h6)
        obtain ⟨_, _, h8⟩ := bind_lift_ok h7
        obtain ⟨_, _, h9⟩ := bind_lift_ok h8
        obtain ⟨_, init, h10⟩ := bind_lift_ok h9
        obtain ⟨_, elems, h11⟩ := bind_lift_ok h10
        obtain ⟨_, enum, h12⟩ := bind_lift_ok h11
        unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at enum
        cases Result.ok_injective enum
        obtain ⟨split, _, move, h13⟩ := bind_body_ok h12
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok h13
        have moved := redistribute (iter := ⟨_, 0#usize⟩) (current.iter elems) (WordsOK.new_children init) move
        rcases split with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          exact ⟨poll.trans moved.1, moved.2⟩
        · cases Result.ok_injective ret
          exact ⟨plug _ current, poll.stop moved⟩
  rcases choice with ⟨_, _, _, arr⟩ | answer
  · obtain ⟨front, branch⟩ := safe
    iterate 4 obtain ⟨_, _, descend⟩ := bind_lift_ok descend
    obtain ⟨⟨_, _⟩, idx, descend⟩ := bind_lift_ok descend
    obtain ⟨_, _, descend⟩ := bind_lift_ok descend
    obtain ⟨sub, rebuild⟩ := branch.update idx
    have tail := ih () _ _ _ _ (MBody.evalWith_call_ok descend) (fun t h => plug _ (rebuild t h)) sub value
    exact ⟨tail.1, front.thenOutcome tail.2⟩
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok descend
    cases Result.ok_injective ret
    exact safe

variable {t t' : nbe.wide.WideReads} {u u' : nbe.wide.Usage} {b b' : limits.Budget}
  {r : core.result.Result Bool Error}

theorem insert {e : U32} {mask : U64}
    (run : let body := wide.WideReads.insert t e mask u b
      body.eval body.entry q = ok ((r, t', u', b'), rest)) :
    Outcome q rest b' r ∧ ∀ {W G R}, WideCacheOK W G R (some t) →
      WordCovers W e mask.val → WideCacheOK W G R (some t') := by
  dsimp only at run
  rw [wide.WideReads.insert.eq_body] at run
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective cast
  obtain ⟨⟨_, _, _, _, _, _⟩, _, write, done⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok done
  cases Result.ok_injective ret
  refine ⟨(store (P := fun _ _ => True) (fun _ _ _ => trivial) trivial write).2, ?_⟩
  intro W G R h covered _ eqTable
  cases Option.some.inj eqTable
  refine ⟨(store (P := fun k v => ∀ x : U32, k.val = x.val → WordCovers W x v.val)
    (h t rfl).1 ?_ write).1, (h t rfl).2⟩
  intro x eq
  rw [from_u64_u32_val] at eq
  exact UScalar.eq_of_val_eq eq ▸ covered

theorem remember {parent f : nbe.EnvId} {hash : U32}
    (run : let body := wide.WideReads.remember_frame t parent hash f u b
      body.eval body.entry q = ok ((r, t', u', b'), rest)) :
    Outcome q rest b' r ∧ ∀ {W G R}, WideCacheOK W G R (some t) →
      WideFrameEntry G R f → WideCacheOK W G R (some t') := by
  dsimp only at run
  rw [wide.WideReads.remember_frame.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective cast
  obtain ⟨⟨_, _, _, _, _, _⟩, _, write, done⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok done
  cases Result.ok_injective ret
  refine ⟨(store (P := fun _ _ => True) (fun _ _ _ => trivial) trivial write).2, ?_⟩
  intro W G R h entry _ eqTable
  cases Option.some.inj eqTable
  exact ⟨(h t rfl).1, (store
    (P := fun _ v => ∃ id : nbe.EnvId, v.val = id.val ∧ WideFrameEntry G R id)
    (h t rfl).2 ⟨f, from_u64_u32_val f, entry⟩ write).1⟩

theorem step (run : let body := wide.WideReads.step t u b
      body.eval body.entry q = ok ((r, t', b'), rest)) :
    Outcome q rest b' r ∧ ∀ {W G R}, WideCacheOK W G R (some t) → WideCacheOK W G R (some t') := by
  dsimp only at run
  rw [wide.WideReads.step.eq_body] at run
  obtain ⟨⟨checked, _⟩, _, poll, done⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok done
  have status := check poll
  cases checked with
  | Err =>
    cases Result.ok_injective ret
    exact ⟨status, fun h => h⟩
  | Ok =>
    obtain ⟨⟨_, _⟩, paid, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨status, fun h => h.debit paid⟩

end Layered.Nbe.Physical.WidePoll
