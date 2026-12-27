import Layered.Nbe.TableHas

/-! # The traversal stack in reverse block order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Pending

abbrev Block := alloc.vec.Vec nbe.wide.Step

def steps (blocks : List Block) : List nbe.wide.Step :=
  blocks.flatMap fun b => b.val.reverse

/-- Only the newest block may be empty. This is what lets a single pop
skip one exhausted block and still distinguish a finished traversal. -/
def Ready (blocks : List Block) : Prop :=
  ∀ b ∈ blocks.tail, b.val ≠ []

variable {blocks : List Block} {b b' : Block} {step : nbe.wide.Step}

theorem fresh (h : Ready (b :: blocks)) (full : b.val.length = 256)
    (empty : b'.val = []) : Ready (b' :: b :: blocks) ∧
    steps (b' :: b :: blocks) = steps (b :: blocks) := by
  constructor
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | rest
    · intro nil
      simp [nil] at full
    · exact h _ rest
  · simp [steps, empty]

theorem push (h : Ready (b :: blocks)) (run : alloc.vec.Vec.push b step = ok b') :
    Ready (b' :: blocks) ∧ steps (b' :: blocks) = step :: steps (b :: blocks) := by
  exact ⟨h, by simp [steps, vec_push run]⟩

theorem skip (h : Ready (b :: blocks)) (empty : b.val = []) :
    (∀ v ∈ blocks, v.val ≠ []) ∧ steps (b :: blocks) = steps blocks :=
  ⟨h, by simp [steps, empty]⟩

theorem pop {result : Option nbe.wide.Step} (h : Ready (b :: blocks)) (live : b.val ≠ [])
    (run : alloc.vec.Vec.pop alloc.alloc.Global b = ok (result, b')) :
    Ready (b' :: blocks) ∧ ∃ x, result = some x ∧ steps (b :: blocks) = x :: steps (b' :: blocks) := by
  refine ⟨h, ?_⟩
  cases result with
  | none => exact (live ((vec_pop run).1 rfl).1).elim
  | some x => exact ⟨x, rfl, by simp [steps, (vec_pop run).2 x rfl]⟩

variable {s s' : nbe.wide.Pending} {u u' : nbe.wide.Usage}

private theorem fresh_ready (h : Ready s.fromBack)
    (test : core.option.Option.is_none_or
      nbe.wide.Pending.push.closure.Insts.CoreOpsFunctionFnOnceTupleShared0VecStepBool
      s.fromBack.head? () = ok true) :
    Ready (alloc.vec.Vec.with_capacity nbe.wide.Step nbe.wide.BLOCK :: s.fromBack) ∧
    steps (alloc.vec.Vec.with_capacity nbe.wide.Step nbe.wide.BLOCK :: s.fromBack) =
      steps s.fromBack := by
  rcases s with ⟨_ | ⟨b, bs⟩⟩
  · exact ⟨by simp [Ready], rfl⟩
  · have eq : decide (alloc.vec.Vec.len b = nbe.wide.BLOCK) = true :=
      Result.ok_injective test
    have length := congrArg (·.val) (of_decide_eq_true eq)
    rw [nbe.wide.BLOCK] at length
    exact fresh h length rfl

theorem push_spec (h : Ready s.fromBack)
    (run : nbe.wide.Pending.push s step u = ok (s', u')) :
    Ready s'.fromBack ∧ steps s'.fromBack = step :: steps s.fromBack := by
  rw [nbe.wide.Pending.push, alloc.collections.linked_list.LinkedList.back, bind_ok] at run
  obtain ⟨grow, test, run⟩ := bind_eq_ok run
  cases grow with
  | true =>
    obtain ⟨ready, eq⟩ := fresh_ready h test
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    simp only [alloc.collections.linked_list.LinkedList.push_back, bind_ok,
      alloc.collections.linked_list.LinkedList.back_mut, core.option.Option.unwrapMut0T0] at run
    obtain ⟨_, unwrapped, run⟩ := bind_eq_ok run
    cases Result.ok_injective unwrapped
    obtain ⟨_, pushed, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rw [← eq]
    exact push ready pushed
  | false =>
    rcases s with ⟨_ | ⟨b, bs⟩⟩
    · have impossible : true = false := Result.ok_injective test
      cases impossible
    · simp only [Bool.false_eq_true, ↓reduceIte, alloc.collections.linked_list.LinkedList.back_mut,
        bind_ok, core.option.Option.unwrapMut0T0] at run
      obtain ⟨_, unwrapped, run⟩ := bind_eq_ok run
      cases Result.ok_injective unwrapped
      obtain ⟨_, pushed, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact push h pushed

theorem pop_spec {result : Option nbe.wide.Step} (h : Ready s.fromBack)
    (run : nbe.wide.Pending.pop s u = ok (result, s', u')) :
    Ready s'.fromBack ∧ steps s.fromBack =
      match result with
      | none => []
      | some x => x :: steps s'.fromBack := by
  rw [nbe.wide.Pending.pop, alloc.collections.linked_list.LinkedList.back, bind_ok] at run
  rcases s with ⟨_ | ⟨b, bs⟩⟩
  · cases Result.ok_injective run
    exact ⟨h, rfl⟩
  obtain ⟨empty, check, run⟩ := bind_eq_ok run
  unfold alloc.vec.Vec.is_empty at check
  cases Result.ok_injective check
  obtain ⟨⟨ll, usage⟩, trim, run⟩ := bind_eq_ok run
  have trimmed : (∀ v ∈ ll.fromBack, v.val ≠ []) ∧ steps (b :: bs) = steps ll.fromBack := by
    split at trim
    · rename_i eq
      rw [alloc.collections.linked_list.LinkedList.pop_back, bind_ok] at trim
      obtain ⟨_, unwrapped, trim⟩ := bind_eq_ok trim
      cases Result.ok_injective unwrapped
      obtain ⟨_, _, trim⟩ := bind_eq_ok trim
      obtain ⟨_, _, trim⟩ := bind_eq_ok trim
      cases Result.ok_injective trim
      exact skip h (List.isEmpty_iff.mp eq)
    · rename_i ne
      cases Result.ok_injective trim
      refine ⟨?_, rfl⟩
      intro v mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact fun nil => ne (List.isEmpty_iff.mpr nil)
      · exact h _ rest
  obtain ⟨live, eq⟩ := trimmed
  change Ready s'.fromBack ∧ steps (b :: bs) = _
  rw [eq]
  rcases ll with ⟨_ | ⟨top, tail⟩⟩
  · obtain ⟨_, back, run⟩ := bind_eq_ok run
    unfold alloc.collections.linked_list.LinkedList.back_mut at back
    cases Result.ok_injective back
    cases Result.ok_injective run
    exact ⟨by simp [Ready], rfl⟩
  · obtain ⟨_, back, run⟩ := bind_eq_ok run
    unfold alloc.collections.linked_list.LinkedList.back_mut at back
    cases Result.ok_injective back
    obtain ⟨⟨_, _⟩, popped, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    have ready : Ready (top :: tail) := fun v mem => live v (List.mem_cons_of_mem _ mem)
    obtain ⟨next, x, rfl, eq⟩ := pop ready (live top (by simp)) popped
    exact ⟨next, eq⟩

end Layered.Nbe.Physical.Pending
