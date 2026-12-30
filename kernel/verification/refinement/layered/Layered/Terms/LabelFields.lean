import LeapRefinement.Terms.Store

/-! # Canonical binder fields in packed rows

The decoder reads a Boolean from a let and omits the padding word. A round trip through the image loader also needs the original bits and padding to be canonical.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Terms

def LabelFields (s : scope_backend.Storage) (p : scope_backend.PackedNode) : Prop :=
  match p.kind with
  | .Lam | .Pi => True
  | .Let => (packedBinderInfo p).val ≤ 1 ∧
      ∃ pair, arenaCell s.extra (p.b.val + 1) = some pair ∧ pair.val[1]? = some 0#u32
  | _ => packedBinderInfo p = 0#u8

def StoreLabels (s : scope_backend.Storage) : Prop :=
  ∀ i p, arenaCell s.packed i = some p → LabelFields s p

theorem LabelFields.mono {s t : scope_backend.Storage} {p : scope_backend.PackedNode}
    (h : LabelFields s p) (ext : ArenaExtends s.extra t.extra) : LabelFields t p := by
  unfold LabelFields at *
  cases hk : p.kind <;> rw [hk] at h <;> try exact h
  obtain ⟨le, pair, cell, pad⟩ := h
  exact ⟨le, pair, ext _ _ cell, pad⟩

theorem StoreLabels.congr {s t : scope_backend.Storage} (h : StoreLabels s)
    (hp : t.packed = s.packed) (he : t.extra = s.extra) : StoreLabels t := by
  intro i p cell
  rw [hp] at cell
  exact (h i p cell).mono (he ▸ ArenaExtends.refl _)

theorem StoreLabels.of_cells {s t : scope_backend.Storage} (h : StoreLabels s)
    (hp : arenaCell t.packed = arenaCell s.packed)
    (he : arenaCell t.extra = arenaCell s.extra) : StoreLabels t := by
  intro i p cell
  rw [hp] at cell
  exact (h i p cell).mono (fun j x hx => by rw [he]; exact hx)

/-- A newly written cell must satisfy the format checks. Existing rows keep both their bits and their side records. -/
theorem StoreLabels.push {s t : scope_backend.Storage} {i : U32}
    (h : StoreLabels s) (src : TermStoreWF s) (dst : TermStoreWF t)
    (ext : TermArenasExtend s t) (len : termLen t = termLen s + 1)
    (pos : i.val = termLen s)
    (fresh : ∀ p, arenaCell t.packed i.val = some p → LabelFields t p) : StoreLabels t := by
  intro j p cell
  by_cases eq : j = i.val
  · subst j; exact fresh p cell
  have before : j < arenaLen s.packed := by
    have := dst.packed.some_lt cell
    unfold termLen at len pos
    omega
  obtain ⟨q, hq⟩ := src.packed.cells j before
  cases Option.some.inj ((ext.packed _ _ hq).symm.trans cell)
  exact (h j p hq).mono ext.extra

end Layered.Terms
