import Layered.Nbe.Physical.WideTable
import Layered.Nbe.Physical.WideFrame

/-! # Reconstructing the parent below a wide window -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe.Physical.WideSuffix

private abbrev Reverse := core.iter.adapters.rev.Rev (core.ops.range.Range U32)

private theorem next_rev {it it' : Reverse} {o : Option U32}
    (ordered : it.iter.start.val ≤ it.iter.«end».val)
    (step : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) it = ok (o, it')) :
    (o = none ∧ it.iter.start.val = it.iter.«end».val) ∨
    ∃ i, o = some i ∧ it'.iter.start = it.iter.start ∧ it'.iter.«end» = i ∧
      it.iter.start.val ≤ i.val ∧ it.iter.«end».val = i.val + 1 := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at step
  obtain ⟨⟨item, rest⟩, back, step⟩ := bind_eq_ok step
  cases Result.ok_injective step
  dsimp only [core.ops.range.Range.Insts.DoubleEndedIterator] at back
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    core.iter.range.StepU32 core.iter.range.UScalarStep core.cmp.PartialOrdU32
    core.cmp.impls.PartialOrdU32.lt at back
  by_cases lt : it.iter.start.val < it.iter.«end».val
  · simp only [lt, decide_true, ↓reduceIte, bind_ok] at back
    obtain ⟨prev, checked, back⟩ := bind_eq_ok back
    cases prev with
    | none => simp at back
    | some i =>
      cases Result.ok_injective back
      have prev : i.val = it.iter.«end».val - 1 := by
        unfold core.iter.range.UScalarStep.backward_checked at checked
        split at checked
        · cases Option.some.inj (Result.ok_injective checked)
          rfl
        · cases Result.ok_injective checked
      exact .inr ⟨i, rfl, rfl, rfl, by omega, by omega⟩
  · simp [lt] at back
    exact .inl ⟨back.1.symm, by omega⟩

/-- Rebuild the tail in reverse index order. A failed lookup declines without
undoing earlier extensions, whose readings and origins remain valid. -/
theorem rebuild {W : World} {Δ : Ctx} {source : LocalOrigin} {frame : CEnv}
    {id : nbe.EnvId} {k offset : U32} {outer : core.ops.range.Range U32} {node : nbe.EnvNode}
    {ev : env.Environment} {ctx : synthetic.Context} (allow : source.Allows Δ) :
    ∀ (it : Reverse) (en : nbe.Engine) (tail : nbe.EnvId)
      (r : Option nbe.EnvId) (out : nbe.Engine) (G : Ghost) (τ : CEnv),
      Inv W G Δ en → EnvRep (EngineRd en) id frame → EnvRep (EngineRd en) tail τ →
      UsableBy source (G.handles.env id) → UsableBy source (G.handles.env tail) →
      it.iter.start.val ≤ it.iter.«end».val → τ.cells = frame.cells.drop it.iter.«end».val →
      nbe.Engine.wide_suffix_loop0_loop0 it en id k outer offset node tail ev ctx = ok (r, out) →
      ∃ G', EnginePost W G Δ en out G' ∧ out.first_trial_env = en.first_trial_env ∧
        ∀ parent, r = some parent → ∃ σ, EnvRep (EngineRd out) parent σ ∧
          σ.cells = frame.cells.drop it.iter.start.val ∧ UsableBy source (G'.handles.env parent) := by
  partial_induct nbe.Engine.wide_suffix_loop0_loop0
  intro rec ih it en tail r out G τ inv read parent usable tailUse ordered cells run
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  rcases next_rev ordered step with ⟨rfl, done⟩ | ⟨i, rfl, start, stop, lower, index⟩
  · cases Result.ok_injective run
    refine ⟨G, .refl inv, rfl, fun _ same => ?_⟩
    cases same
    exact ⟨τ, parent, done.symm ▸ cells, tailUse⟩
  obtain ⟨_, view, run⟩ := bind_eq_ok run
  obtain ⟨found, lookup, run⟩ := bind_eq_ok run
  obtain ⟨_, project, run⟩ := bind_eq_ok run
  cases found with
  | Err =>
    cases Result.ok_injective project
    cases Result.ok_injective run
    exact ⟨G, .refl inv, rfl, fun _ h => by cases h⟩
  | Ok v =>
    cases Result.ok_injective project
    obtain ⟨⟨newTail, mid⟩, push, run⟩ := bind_eq_ok run
    obtain ⟨atCell, a, value, valRead⟩ := view_lookup_spec view inv.cache.envChain read lookup
    have valUse : UsableBy source (G.handles.val v) :=
      fun d auth => inv.envOrigin id frame i.val v read atCell d (usable d auth)
    obtain ⟨G₁, post, pushed, joined⟩ :=
      inv.of_extend parent valRead (tailUse Δ allow) (valUse Δ allow) push
    have same : mid.first_trial_env = en.first_trial_env := by
      obtain ⟨_, _, _, _, _, _, kept, _⟩ :=
        extend_spec inv.clearable.extended (fun f active => (inv.intern f active).ready.extended)
          inv.clearable.envsBound inv.cache.envChain (inv.intern.extended inv.cache.extended) parent valRead push
      rw [kept]
    have frameUse : UsableBy source (G₁.handles.env id) := by
      rw [post.ghost.envOrigin read]
      exact usable
    have newUse : UsableBy source (G₁.handles.env newTail) :=
      fun d auth => joined d (origin_join_refines tailUse valUse d auth)
    obtain ⟨G', suffix, trial, result⟩ :=
      ih next mid newTail r out G₁ (τ.push a) post.inv
        (read.mono post.ext) pushed frameUse newUse (by rw [start, stop]; exact lower)
        (by rw [stop]; exact wideSuffix_push (by rw [index] at cells; exact cells) value) run
    rw [start] at result
    exact ⟨G', post.trans suffix, trial.trans same, result⟩

/-- If the walk reaches a registered frame after k pushes, the parent has
already discarded 64 positions of that frame. Put back the last k positions. -/
theorem registered {W G Δ en} {source current : CEnv} {id : nbe.EnvId} {node : nbe.EnvNode}
    {o : LocalOrigin} {k : U32} {outer : core.ops.range.Range U32} {start : U32}
    {ev : env.Environment} {ctx : synthetic.Context} {it : Reverse} {r : Option nbe.EnvId} {out : nbe.Engine}
    (inv : Inv W G Δ en) (atId : (EngineRd en).envAt id = some (Rd.EnvCore.ofNode node))
    (read : EnvRep (EngineRd en) id current) (entry : WideFrameEntry G (EngineRd en) id)
    (allow : o.Allows Δ) (usable : UsableBy o (G.handles.env id))
    (cells : current.cells = source.cells.drop k.val) (bound : k.val ≤ 64)
    (sub : lift (U32.wrapping_sub 64#u32 k) = ok start)
    (rev : core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32)
      { start, «end» := 64#u32 } = ok it)
    (run : nbe.Engine.wide_suffix_loop0_loop0 it en id k outer k node node.parent ev ctx = ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ out.first_trial_env = en.first_trial_env ∧
      ∀ parent, r = some parent → ∃ σ, EnvRep (EngineRd out) parent σ ∧
        σ.cells = source.cells.drop 64 ∧ UsableBy o (G'.handles.env parent) := by
  obtain ⟨nd, frame, τ, _, atFrame, frameRead, parent, _, _, _, tail, _, _, origin⟩ := entry
  cases Option.some.inj (atFrame.symm.trans atId)
  have eq := Reads.functional frameRead read
  subst frame
  have parentUse : UsableBy o (G.handles.env node.parent) := by
    rw [origin] at usable
    exact fun d auth => LocalOrigin.join_allows_left (usable d auth)
  unfold core.iter.traits.iterator.Iterator.rev.trait_default
    core.iter.traits.iterator.Iterator.rev.default at rev
  cases Result.ok_injective rev
  have index : start.val = 64 - k.val := by
    cases Result.ok_injective sub
    exact uscalar_wrapping_sub_val _ _ bound
  obtain ⟨G', post, trial, result⟩ := rebuild allow ⟨{ start, «end» := 64#u32 }⟩ en node.parent r out G τ inv read parent usable parentUse
    (by change start.val ≤ 64; omega) tail run
  refine ⟨G', post, trial, fun p hp => ?_⟩
  obtain ⟨σ, rep, drop, use⟩ := result p hp
  change σ.cells = current.cells.drop start.val at drop
  rw [index] at drop
  exact ⟨σ, rep, wideSuffix_done bound cells drop, use⟩

private theorem same_tag {found : Option nbe.EnvId} {id : nbe.EnvId}
    (run : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      nbe.EnvId.Insts.CoreCmpPartialEqEnvId found (some id) = ok true) : found = some id := by
  cases found with
  | none => cases Result.ok_injective run
  | some v =>
    change nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq v id = ok true at run
    unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at run
    exact congrArg some (of_decide_eq_true (Result.ok_injective run))

private theorem indexed {en : nbe.Engine} {id found : nbe.EnvId} {hash : U32}
    (lookup : nbe.env_index.IdIndex.get nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
      nbe.Engine.wide_suffix.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool
      en.s.extended hash id = ok (some found)) : EnvIndexHas en.s.extended id := by
  obtain ⟨mem, eq⟩ := id_index_get_spec envIdCodec _ lookup
  change nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq found id = ok true at eq
  unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at eq
  have same : found = id := of_decide_eq_true (Result.ok_injective eq)
  exact same ▸ mem

private theorem tag {W G Δ en} {id : nbe.EnvId} (inv : Inv W G Δ en)
    (run : nbe.Engine.is_wide_frame en id = ok true) : WideFrameEntry G (EngineRd en) id := by
  unfold nbe.Engine.is_wide_frame at run
  cases table : en.s.wide with
  | none => simp [table] at run
  | some t =>
    rw [table] at run
    iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · cases Result.ok_injective run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · cases Result.ok_injective run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨found, lookup, run⟩ := bind_eq_ok run
    rw [same_tag run] at lookup
    have valid := inv.cache.wide
    rw [table] at valid
    exact valid.frame lookup

theorem current_node {en : nbe.Engine} {id : nbe.EnvId} {node : nbe.EnvNode}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      en.s.envs (UScalar.cast .Usize id) = ok node) :
    (EngineRd en).envAt id = some (Rd.EnvCore.ofNode node) := by
  rw [alloc.vec.Vec.index_slice_index] at read
  unfold alloc.vec.Vec.index_usize at read
  split at read
  · simp at read
  · rename_i atNode
    cases Result.ok_injective read
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at atNode
    simp [Rd.envAt, atNode]

theorem advance {iter next : core.ops.range.Range U32} {item : Option U32}
    (run : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (item, next)) :
    (item = none ∧ iter.«end».val ≤ iter.start.val) ∨
    (item = some iter.start ∧ iter.start.val < iter.«end».val ∧
      next.start.val = iter.start.val + 1 ∧ next.«end» = iter.«end») := by
  have spec := core.iter.range.IteratorRange.next_UScalar_spec (ty := .U32)
    (cloneInst := core.clone.CloneU32) (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepU32 iter ⦃ _ ⦄ at spec
  rw [run, WP.spec_ok] at spec
  obtain ⟨cond, stop⟩ := spec
  split at cond
  · exact .inr ⟨cond.1, by assumption, cond.2, stop⟩
  · exact .inl ⟨cond.1, by omega⟩

noncomputable abbrev walk (en : nbe.Engine) (it : core.ops.range.Range U32) (id : nbe.EnvId) :=
  nbe.Engine.wide_suffix_loop0 en it en.t en.env en.context en.s en.params en.locals
    en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known en.config
    en.string_expansion_supported en.eager en.native en.wide_inference en.wide_remaining en.wanted
    en.d en.depth en.depth_limit en.budget en.admission en.in_whnf en.first_trial_env
    en.trial_evals en.region_at en.region en.dropped_whnf_fps en.region_subst_keys en.closures
    en.spine_search en.retry en.probe en.aborted en.failure id

private theorem walk_spec {W G Δ en} {source current : CEnv} {id : nbe.EnvId}
    {o : LocalOrigin} {it : core.ops.range.Range U32} {r : Option nbe.EnvId} {out : nbe.Engine}
    (inv : Inv W G Δ en) (read : EnvRep (EngineRd en) id current)
    (allow : o.Allows Δ) (usable : UsableBy o (G.handles.env id))
    (cells : current.cells = source.cells.drop it.start.val)
    (stop : it.«end».val = 64) (bound : it.start.val ≤ 64)
    (run : walk en it id = ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ out.first_trial_env = en.first_trial_env ∧
      ∀ parent, r = some parent → ∃ σ, EnvRep (EngineRd out) parent σ ∧
        σ.cells = source.cells.drop 64 ∧ UsableBy o (G'.handles.env parent) := by
  unfold walk nbe.Engine.wide_suffix_loop0 at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  rcases advance step with ⟨rfl, ended⟩ | ⟨rfl, lt, succ, endEq⟩
  · cases Result.ok_injective run
    refine ⟨G, .refl inv, rfl, fun _ same => ?_⟩
    cases same
    rw [show it.start.val = 64 by omega] at cells
    exact ⟨current, read, cells, usable⟩
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  obtain ⟨node, load, run⟩ := bind_eq_ok run
  have atId := current_node (en := en) (id := id) load
  obtain ⟨cons, _, run⟩ := bind_eq_ok run
  obtain ⟨route, choose, run⟩ := bind_eq_ok run
  have cont : route = .inl next → ∃ G', EnginePost W G Δ en out G' ∧
      out.first_trial_env = en.first_trial_env ∧
      ∀ parent, r = some parent → ∃ σ, EnvRep (EngineRd out) parent σ ∧
        σ.cells = source.cells.drop 64 ∧ UsableBy o (G'.handles.env parent) := by
    rintro rfl
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨hit, lookup, run⟩ := bind_eq_ok run
    cases hit with
    | none =>
      cases Result.ok_injective run
      exact ⟨G, .refl inv, rfl, fun _ h => by cases h⟩
    | some found =>
      have mem := indexed (en := en) (id := id) lookup
      obtain ⟨τ, parent, tail, origin⟩ := wideSuffix_index inv atId mem read cells
      exact walk_spec inv parent allow (fun d h => origin d (usable d h))
        (by rw [succ]; exact tail) (by rw [endEq, stop]) (by omega) run
  cases cons with
  | true => exact cont (Result.ok_injective choose).symm
  | false =>
    obtain ⟨dense, _, choose⟩ := bind_eq_ok choose
    cases dense with
    | true => exact cont (Result.ok_injective choose).symm
    | false =>
      obtain ⟨wide, marked, choose⟩ := bind_eq_ok choose
      cases wide with
      | false =>
        cases Result.ok_injective choose
        cases Result.ok_injective run
        exact ⟨G, .refl inv, rfl, fun _ h => by cases h⟩
      | true =>
        obtain ⟨_, sub, choose⟩ := bind_eq_ok choose
        obtain ⟨_, rev, choose⟩ := bind_eq_ok choose
        obtain ⟨⟨_, _⟩, rebuild, choose⟩ := bind_eq_ok choose
        cases Result.ok_injective choose
        cases Result.ok_injective run
        exact registered inv atId read (tag inv marked) allow usable cells bound sub rev rebuild
termination_by 64 - it.start.val
decreasing_by omega

theorem suffix {W G Δ en} {source : CEnv} {id : nbe.EnvId} {r : Option nbe.EnvId} {out : nbe.Engine}
    (inv : Inv W G Δ en) (read : EnvRep (EngineRd en) id source)
    (allow : (G.handles.env id).Allows Δ) (run : nbe.Engine.wide_suffix en id = ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ out.first_trial_env = en.first_trial_env ∧
      ∀ parent, r = some parent → ∃ σ, EnvRep (EngineRd out) parent σ ∧
        σ.cells = source.cells.drop 64 ∧ UsableBy (G.handles.env id) (G'.handles.env parent) :=
  walk_spec (it := ⟨0#u32, 64#u32⟩) inv read allow (.refl _) rfl rfl (Nat.zero_le _) run

end Layered.Nbe.Physical.WideSuffix
