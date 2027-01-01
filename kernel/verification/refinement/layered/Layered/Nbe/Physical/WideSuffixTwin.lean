import Layered.Nbe.Physical.WideScanTwin
import Layered.Nbe.Physical.WideSuffix

/-! # The control state of suffix reconstruction

These facts hold without a world or a ghost. They apply to the worker before
its cursor is known to satisfy the physical invariant. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.WidePoll

def Preserved (en out : nbe.Engine) : Prop :=
  fields out = fields en ∧ out.failure = en.failure

theorem Preserved.refl (en : nbe.Engine) : Preserved en en := ⟨rfl, rfl⟩

theorem Preserved.trans {en mid out : nbe.Engine} (front : Preserved en mid)
    (tail : Preserved mid out) : Preserved en out :=
  ⟨tail.1.trans front.1, tail.2.trans front.2⟩

private theorem extend_fields {en out : nbe.Engine} {parent id : nbe.EnvId} {v : nbe.V} {scratch : Bool}
    (run : nbe.Engine.extend_inner en scratch parent v = ok (id, out)) : Preserved en out := by
  unfold nbe.Engine.extend_inner at run
  obtain ⟨_, _, h1⟩ := bind_eq_ok run
  obtain ⟨found, probe, h2⟩ := bind_eq_ok h1
  rcases found with ⟨_, _, _, _, slot⟩ | hit
  · cases slot with
    | Found =>
      cases Result.ok_injective h2
      exact ⟨rfl, rfl⟩
    | Vacant =>
      iterate 11 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok h2
      split at finish
      · iterate 3 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h2
    split at probe
    · iterate 3 obtain ⟨_, _, probe⟩ := bind_eq_ok probe
      obtain ⟨early, path, ret⟩ := bind_eq_ok probe
      cases early with
      | inl =>
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
      | inr =>
        cases Result.ok_injective ret
        split at path
        · obtain ⟨_, _, h3⟩ := bind_eq_ok path
          obtain ⟨choice, lookup, endPath⟩ := bind_eq_ok h3
          cases choice with
          | inl => cases Result.ok_injective endPath
          | inr =>
            cases Result.ok_injective endPath
            split at lookup
            · obtain ⟨found, _, h4⟩ := bind_eq_ok lookup
              cases found <;> cases Result.ok_injective h4
              exact ⟨rfl, rfl⟩
            · cases Result.ok_injective lookup
        · cases Result.ok_injective path
    · obtain ⟨_, _, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe

private theorem rebuild_fields {id : nbe.EnvId} {k offset : U32}
    {outer : core.ops.range.Range U32} {node : nbe.EnvNode} {ev : env.Environment} {ctx : synthetic.Context} :
    ∀ (it : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (en : nbe.Engine) (tail : nbe.EnvId)
      (r : Option nbe.EnvId) (out : nbe.Engine),
      nbe.Engine.wide_suffix_loop0_loop0 it en id k outer offset node tail ev ctx = ok (r, out) →
      Preserved en out := by
  partial_induct nbe.Engine.wide_suffix_loop0_loop0
  intro rec ih it en tail r out run
  dsimp only at run
  obtain ⟨⟨item, next⟩, _, h1⟩ := bind_eq_ok run
  cases item with
  | none => cases Result.ok_injective h1; exact .refl _
  | some =>
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    obtain ⟨_, _, h3⟩ := bind_eq_ok h2
    obtain ⟨opt, _, h4⟩ := bind_eq_ok h3
    cases opt with
    | none => cases Result.ok_injective h4; exact .refl _
    | some =>
      obtain ⟨⟨_, _⟩, push, recur⟩ := bind_eq_ok h4
      dsimp only [nbe.Engine.extend, nbe.Engine.extend_scratch] at push
      split at push <;> exact (extend_fields push).trans (ih _ _ _ _ _ recur)

private theorem walk_fields {en out : nbe.Engine} {id : nbe.EnvId} {it : core.ops.range.Range U32}
    {r : Option nbe.EnvId} (run : WideSuffix.walk en it id = ok (r, out)) : Preserved en out := by
  unfold WideSuffix.walk nbe.Engine.wide_suffix_loop0 at run
  obtain ⟨⟨item, next⟩, step, h1⟩ := bind_eq_ok run
  rcases WideSuffix.advance step with ⟨rfl, _⟩ | ⟨rfl, lt, succ, endEq⟩
  · cases Result.ok_injective h1; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, h2⟩ := bind_eq_ok h1
  obtain ⟨_, _, h3⟩ := bind_eq_ok h2
  obtain ⟨cons, _, h4⟩ := bind_eq_ok h3
  obtain ⟨route, choose, more⟩ := bind_eq_ok h4
  have cont : route = .inl next → Preserved en out := by
    rintro rfl
    obtain ⟨_, _, h5⟩ := bind_eq_ok more
    obtain ⟨hit, _, h6⟩ := bind_eq_ok h5
    cases hit with
    | none => cases Result.ok_injective h6; exact ⟨rfl, rfl⟩
    | some => exact walk_fields (it := next) h6
  cases cons with
  | true => exact cont (Result.ok_injective choose).symm
  | false =>
    obtain ⟨dense, _, h5⟩ := bind_eq_ok choose
    cases dense with
    | true => exact cont (Result.ok_injective h5).symm
    | false =>
      obtain ⟨marked, _, h6⟩ := bind_eq_ok h5
      cases marked with
      | false =>
        cases Result.ok_injective h6
        cases Result.ok_injective more
        exact ⟨rfl, rfl⟩
      | true =>
        obtain ⟨_, _, h7⟩ := bind_eq_ok h6
        obtain ⟨_, _, h8⟩ := bind_eq_ok h7
        obtain ⟨⟨_, _⟩, rebuild, h9⟩ := bind_eq_ok h8
        cases Result.ok_injective h9
        cases Result.ok_injective more
        exact rebuild_fields _ _ _ _ _ rebuild
termination_by it.«end».val - it.start.val
decreasing_by rw [endEq, succ]; omega

theorem suffix_fields {en out : nbe.Engine} {id : nbe.EnvId} {r : Option nbe.EnvId}
    (run : nbe.Engine.wide_suffix en id = ok (r, out)) : Preserved en out :=
  walk_fields (it := ⟨0#u32, 64#u32⟩) run

end Layered.Nbe.Physical.WidePoll
