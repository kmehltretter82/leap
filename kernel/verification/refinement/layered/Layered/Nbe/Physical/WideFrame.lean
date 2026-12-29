import Layered.Nbe.Physical.KeyEnvFrames
import Layered.Nbe.Physical.WideWord

/-! # A sparse prefix over an unchanged suffix -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe.Physical

/-- Substitution belongs to the source even when the tail has a different substitution. -/
def wideWindow (σ : CEnv) (mask : Nat) : CEnv :=
  .mk σ.substOpt ((σ.sparseWindow (maskIndices 64 mask) 0 64).cells ++ σ.cells.drop 64)

theorem wideWindow_cell (σ : CEnv) (mask i : Nat) :
    (wideWindow σ mask).cell i =
      if i < 64 ∧ mask.testBit i = false then none else σ.cell i := by
  unfold wideWindow CEnv.cell
  rw [CEnv.cells]
  by_cases hi : i < 64
  · rw [List.getElem?_append_left (by rw [CEnv.sparseWindow_length]; exact hi),
      CEnv.sparseWindow_get hi, Nat.zero_add, Option.join_some]
    cases hb : mask.testBit i <;> simp [maskIndices_mem, hi, hb, CEnv.cell]
  · rw [List.getElem?_append_right (by rw [CEnv.sparseWindow_length]; omega),
      CEnv.sparseWindow_length, List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_lt hi),
      ite_eq_right (fun h => hi h.1)]

theorem wideWindow_restricts (σ : CEnv) (mask : Nat) : (wideWindow σ mask).Restricts σ := by
  refine ⟨rfl, fun i a h => ?_⟩
  rw [wideWindow_cell] at h
  split at h
  · cases h
  · exact h

theorem WordCovers.agree {W : World} {e : U32} {mask : Nat} (h : WordCovers W e mask) (σ : CEnv) :
    Agree W e (wideWindow σ mask) σ := by
  refine ⟨rfl, fun i used => ?_⟩
  rw [wideWindow_cell, ite_eq_right (fun omitted => used (h i omitted.1 omitted.2))]

/-- The extension index identifies one ordinary push, even when the node itself is dense. -/
theorem wideSuffix_parent {source parent : CEnv} {a : CVal} {k : Nat}
    (h : (parent.push a).cells = source.cells.drop k) :
    parent.cells = source.cells.drop (k + 1) := by
  rw [← List.drop_drop, ← h]
  rfl

/-- Each iteration of the reverse loop puts back one position from the sparse frame.
The index counts holes as well as retained bindings. -/
theorem wideSuffix_push {frame tail : CEnv} {a : CVal} {i : Nat}
    (h : tail.cells = frame.cells.drop (i + 1)) (read : frame.cell i = some a) :
    (tail.push a).cells = frame.cells.drop i := by
  have found : frame.cells[i]? = some (some a) := Option.join_eq_some_iff.mp read
  obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.drop_eq_getElem_cons lt, value, ← h]
  rfl

theorem wideSuffix_done {source frame tail : CEnv} {k : Nat} (hk : k ≤ 64)
    (h : frame.cells = source.cells.drop k) (t : tail.cells = frame.cells.drop (64 - k)) :
    tail.cells = source.cells.drop 64 := by
  rw [t, h, List.drop_drop, Nat.add_sub_of_le hk]

theorem wideWindow_read {R R' : Rd} {source target : nbe.EnvId} {σ τ : CEnv}
    {node : Rd.EnvCore} {fr : FrameRegion}
    (hsrc : EnvRep R source σ) (hx : StoreExtends R R')
    (hnd : R'.envAt target = some node)
    (hframed : node.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord node.frame_start = false)
    (hreg : node.region = fr)
    (hsub : R'.SubstOptReads node.subst σ.substOpt)
    (hlen : node.len.val = σ.cells.length) (hwide : 64 < σ.cells.length)
    (hcap : ∀ i, i < 64 → fr.mask.val.testBit i = true →
      ∃ v, frameValue R'.s fr i = some v ∧ EnvHasCell R source i v)
    (hpar : EnvRep R' node.parent τ) (htail : τ.cells = σ.cells.drop 64) :
    EnvRep R' target (wideWindow σ fr.mask.val) := by
  have hbits : ∀ i, i < 64 → (fr.mask.val.testBit i = true ↔ 0 + i ∈ maskIndices 64 fr.mask.val) :=
    fun i hi => by rw [Nat.zero_add, maskIndices_mem, and_iff_right hi]
  obtain ⟨holes, avail, vals⟩ := sparse_window_cells hsrc hx hbits
    (fun i hi hb => by rw [Nat.zero_add]; exact hcap i hi hb)
  cases τ with
  | mk g tail =>
    change tail = σ.cells.drop 64 at htail
    subst tail
    exact Reads.chain hnd hframed hnotDense hreg (Nat.le_refl 64) hsub hpar
      (by rw [List.length_drop]; omega) (CEnv.sparseWindow_length _ _ _ _)
      (by rw [List.length_drop]; omega) holes avail vals

/-- For an indexed extension, the physical parent supplies the previous stack and
a compatible origin. The argument does not inspect the node's dense encoding. -/
theorem wideSuffix_index {W G Δ en} {id : nbe.EnvId} {nd : Rd.EnvCore} {source current : CEnv}
    {k : Nat} (inv : Inv W G Δ en) (atId : (EngineRd en).envAt id = some nd)
    (indexed : EnvIndexHas en.s.extended id) (read : EnvRep (EngineRd en) id current)
    (cells : current.cells = source.cells.drop k) :
    ∃ parent, EnvRep (EngineRd en) nd.parent parent ∧ parent.cells = source.cells.drop (k + 1) ∧
      UsableBy (G.handles.env id) (G.handles.env nd.parent) := by
  obtain ⟨n, hn, hp, hv, origin⟩ := inv.cache.extendedOrigin id indexed
  cases hn.symm.trans atId
  obtain ⟨pn, hpn⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨parent, hparent⟩ := inv.envsRead.1 _ _ hpn
  simp only [Rd.slotVal, Option.isSome_map] at hv
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨a, ha⟩ := inv.valsRead _ _ hslot
  obtain ⟨node, hn', push⟩ := inv.cache.extended id indexed
  cases hn'.symm.trans hn
  have eq := Reads.functional read (push _ (.refl _) parent a hparent ha)
  subst current
  refine ⟨parent, hparent, wideSuffix_parent cells, ?_⟩
  rw [origin]
  exact fun _ h => LocalOrigin.join_allows_left h

/-- The suffix and all retained handles are usable in the source context. Their
join therefore admits that context, and also licenses every component. -/
theorem wideWindow_origin {G : Ghost} {R : Rd} {Δ : Ctx} {source parent : nbe.EnvId}
    {σ : CEnv} {vs : List nbe.V} (env : EnvOriginOK G R) (read : EnvRep R source σ)
    (allow : (G.handles.env source).Allows Δ)
    (suffix : UsableBy (G.handles.env source) (G.handles.env parent))
    (kept : ∀ v ∈ vs, ∃ i, EnvHasCell R source i v) :
    let joined := (G.handles.env parent).join (LocalOrigin.joinList (vs.map G.handles.val))
    UsableBy (G.handles.env source) joined ∧ UsableBy joined (G.handles.env parent) ∧
    ∀ v ∈ vs, UsableBy joined (G.handles.val v) := by
  have usable : ∀ o ∈ vs.map G.handles.val, UsableBy (G.handles.env source) o := by
    intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
    obtain ⟨i, cell⟩ := kept v hv
    exact env source σ i v read cell
  obtain ⟨-, left, right⟩ := LocalOrigin.joinList_allows_refines (suffix Δ allow)
    (fun o ho => usable o ho Δ allow)
  exact ⟨origin_join_refines suffix (origin_joinList_refines usable), left,
    fun v hv => right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩

/-- A matching slice determines all stored handles, including the inline singleton. -/
theorem FrameStorage.eq_captured {R : Rd} {node : Rd.EnvCore} {vs captured : List nbe.V}
    (stored : FrameStorage R node vs) (size : vs.length = captured.length)
    (inline : captured.length = 1 → captured = [node.value])
    (many : captured.length ≠ 1 → ∀ k (hk : k < captured.length),
      R.s.frame_values.val[node.frame_start.val + k]? = some (captured[k]'hk)) :
    vs = captured := by
  rcases stored with ⟨one, eq, -⟩ | ⟨ne, slots⟩
  · exact eq.trans (inline (size.symm.trans one)).symm
  · apply List.ext_getElem size
    intro k hv hc
    exact Option.some.inj ((slots k hv).1.symm.trans (many (fun h => ne (size.trans h)) k hc))

theorem FrameStorage.at_bit {R : Rd} {node : Rd.EnvCore} {vs : List nbe.V}
    (stored : FrameStorage R node vs) (size : vs.length = (maskIndices 64 node.presence.val).length)
    {i : Nat} (hi : i < 64) (bit : node.presence.val.testBit i = true) :
    frameValue R.s node.region i = vs[bitsBelow node.presence.val i]? := by
  have pos := maskIndices_at hi bit
  have lt : bitsBelow node.presence.val i < vs.length := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp pos).1
  unfold frameValue
  change (if node.presence.val = 2 ^ i then some node.value else
    R.s.frame_values.val[node.frame_start.val + bitsBelow node.presence.val i]?) = _
  rcases stored with ⟨one, eq, -⟩ | ⟨ne, slots⟩
  · obtain ⟨j, hj⟩ := u64_isPowerOfTwo_iff_len_one.mpr (size.symm.trans one)
    rw [hj, Nat.testBit_two_pow] at bit
    have same := of_decide_eq_true bit
    have first : bitsBelow node.presence.val i = 0 := by omega
    rw [first, eq, ite_eq_left (by rw [hj, same])]
    rfl
  · have notOne : node.presence.val ≠ 2 ^ i :=
      fun h => ne (size.trans (u64_isPowerOfTwo_iff_len_one.mp ⟨i, h⟩))
    rw [ite_eq_right notOne, List.getElem?_eq_getElem lt]
    exact (slots _ lt).1

theorem FrameStorage.read_window {R R' : Rd} {source target : nbe.EnvId}
    {σ τ : CEnv} {node : Rd.EnvCore} {captured : List nbe.V}
    (stored : FrameStorage R' node captured) (read : EnvRep R source σ) (hx : StoreExtends R R')
    (atId : R'.envAt target = some node)
    (framed : node.frame_start ≠ nbe.NONE) (sparse : isDenseFrameWord node.frame_start = false)
    (wide : 64 < node.len.val) (sub : R.SubstOptReads node.subst σ.substOpt)
    (len : node.len.val = σ.cells.length)
    (parent : EnvRep R node.parent τ) (tail : τ.cells = σ.cells.drop 64)
    (size : captured.length = (maskIndices 64 node.presence.val).length)
    (cells : ∀ k (hk : k < captured.length),
      EnvHasCell R source ((maskIndices 64 node.presence.val)[k]'(size ▸ hk)) (captured[k]'hk)) :
    EnvRep R' target (wideWindow σ node.presence.val) := by
  have width : 64 < σ.cells.length := Nat.lt_of_lt_of_eq wide len
  refine wideWindow_read (node := node) (fr := node.region) read hx
    atId framed sparse rfl (hx.substOpt sub) len width ?_ (parent.mono hx) tail
  intro i hi bit
  have pos := maskIndices_at hi (show node.presence.val.testBit i = true from bit)
  have lt : bitsBelow node.presence.val i < captured.length := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp pos).1
  have cell := cells _ lt
  rw [List.getElem?_eq_getElem (size ▸ lt)] at pos
  rw [Option.some.inj pos] at cell
  exact ⟨_, (stored.at_bit size hi bit).trans (List.getElem?_eq_getElem lt), cell⟩

/-- Matching the physical parent, metadata and collected values certifies the current
request independently of the expression that originally installed the frame. -/
theorem wideWindow_hit {G : Ghost} {R : Rd} {Δ : Ctx} {source target : nbe.EnvId}
    {σ τ : CEnv} {node : Rd.EnvCore} {captured : List nbe.V}
    (env : EnvOriginOK G R) (read : EnvRep R source σ) (allow : (G.handles.env source).Allows Δ)
    (entry : WideFrameEntry G R target) (atId : R.envAt target = some node)
    (sub : R.SubstOptReads node.subst σ.substOpt) (len : node.len.val = σ.cells.length)
    (parent : EnvRep R node.parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env source) (G.handles.env node.parent))
    (size : captured.length = (maskIndices 64 node.presence.val).length)
    (cells : ∀ k (hk : k < captured.length),
      EnvHasCell R source ((maskIndices 64 node.presence.val)[k]'(size ▸ hk)) (captured[k]'hk))
    (inline : captured.length = 1 → captured = [node.value])
    (many : captured.length ≠ 1 → ∀ k (hk : k < captured.length),
      R.s.frame_values.val[node.frame_start.val + k]? = some (captured[k]'hk)) :
    EnvRep R target (wideWindow σ node.presence.val) ∧
    UsableBy (G.handles.env source) (G.handles.env target) := by
  obtain ⟨nd, _, _, vs, atNode, _, _, framed, sparse, wide, _, count, stored, origin⟩ := entry
  have nodes := Option.some.inj (atNode.symm.trans atId)
  subst nd
  have sizes : vs.length = captured.length := count.trans size.symm
  have eq := stored.eq_captured sizes inline many
  subst vs
  constructor
  · exact stored.read_window read (.refl _) atId framed sparse wide sub len parent tail size cells
  · rw [origin]
    refine (wideWindow_origin (vs := captured) env read allow suffix ?_).1
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    exact ⟨_, cells k hk⟩

/-- Even before registration, every reachable value of a new frame is usable by
its origin. A chain lookup goes through the existing suffix, including its holes. -/
theorem FrameStorage.wide_origin {G : Ghost} {R R' : Rd} {target : nbe.EnvId} {τ : CEnv}
    {node : Rd.EnvCore} {captured : List nbe.V} {o : LocalOrigin}
    (stored : FrameStorage R' node captured) (size : captured.length = (maskIndices 64 node.presence.val).length)
    (hx : StoreExtends R R') (env : EnvOriginOK G R) (atId : R'.envAt target = some node)
    (framed : node.frame_start ≠ nbe.NONE) (sparse : isDenseFrameWord node.frame_start = false)
    (parent : EnvRep R node.parent τ)
    (suffix : UsableBy o (G.handles.env node.parent))
    (prefixes : ∀ v ∈ captured, UsableBy o (G.handles.val v)) :
    ∀ j v, EnvHasCell R' target j v → UsableBy o (G.handles.val v) := by
  intro j v hc
  cases hc with
  | consZero he hf _ => rw [atId] at he; cases he; exact absurd hf framed
  | consSucc he hf _ _ => rw [atId] at he; cases he; exact absurd hf framed
  | dense he _ hd _ _ => rw [atId] at he; cases he; rw [sparse] at hd; cases hd
  | frame he _ _ hi _ bit value =>
    rw [atId] at he
    cases he
    rw [stored.at_bit size hi bit] at value
    exact prefixes v (List.mem_of_getElem? value)
  | chain he _ _ _ _ _ cell =>
    rw [atId] at he
    cases he
    exact LocalOrigin.Refines.trans (env _ _ _ _ parent (cell.back_of_envRep hx parent)) suffix

theorem wideWindow_drop (σ : CEnv) (mask : Nat) :
    (wideWindow σ mask).cells.drop 64 = σ.cells.drop 64 := by
  unfold wideWindow
  rw [CEnv.cells, List.drop_append_of_le_length (by rw [CEnv.sparseWindow_length])]
  rw [List.drop_eq_nil_of_le (by rw [CEnv.sparseWindow_length]), List.nil_append]

/-- Registration may fail after the ordinary store has acquired a valid frame.
The index needs only the evidence established at installation. -/
theorem wideWindow_entry {G G' : Ghost} {R R' : Rd} {target : nbe.EnvId} {σ τ : CEnv}
    {node : Rd.EnvCore} {captured : List nbe.V}
    (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (atId : R'.envAt target = some node)
    (framed : node.frame_start ≠ nbe.NONE) (sparse : isDenseFrameWord node.frame_start = false)
    (wide : 64 < node.len.val) (parent : EnvRep R node.parent τ) (tail : τ.cells = σ.cells.drop 64)
    (read : EnvRep R' target (wideWindow σ node.presence.val))
    (size : captured.length = (maskIndices 64 node.presence.val).length)
    (stored : FrameStorage R node captured)
    (origin : G'.handles.env target =
      (G.handles.env node.parent).join (LocalOrigin.joinList (captured.map G.handles.val))) :
    WideFrameEntry G' R' target := by
  refine ⟨node, _, τ, captured, atId, read, parent.mono hx, framed, sparse, wide, ?_, size,
    stored.mono hx, ?_⟩
  · rw [wideWindow_drop, tail]
  · rw [stored.origins hg, hg.envOrigin parent, origin]

end Layered.Nbe.Physical
