import Layered.Nbe.Physical.Inv

/-! # Decoding a packed node for exact and conservative support traversals -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

private theorem array_index_usize_eq_ke {α : Type} {N : Usize} {a : Array α N} {i : Usize} {x : α}
    (h : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by
    unfold Array.index_usize at h
    cases hg : a.val[i.val]? with
    | none => simp [hg] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := Array.index_usize_spec a i (by have := a.property; omega)
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

theorem view_node_world {W : World} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {nv : scope_backend.NodeView}
    (hw : WorldMatches W en) (hvw : nbe.Engine.view en = ok vw)
    (hnv : nbe.View.view_node vw e = ok nv) :
    ∃ nd, W.node e = some nd ∧
      (∀ i, nv = .Bound i → nd = .Bound i) ∧
      (∀ a b, nv = .App a b → nd = .App a b) ∧
      (∀ a b, nv = .Lam a b → nd = .Lam a b) ∧
      (∀ a b, nv = .Pi a b → nd = .Pi a b) ∧
      (∀ a v b, nv = .Let a v b → nd = .Let a v b) ∧
      (∀ t i s, nv = .Proj t i s → nd = .Proj t i s) ∧
      ((∀ i, nv ≠ .Bound i) → (∀ a b, nv ≠ .App a b) → (∀ a b, nv ≠ .Lam a b) →
       (∀ a b, nv ≠ .Pi a b) → (∀ a v b, nv ≠ .Let a v b) → (∀ t i s, nv ≠ .Proj t i s) →
       ∀ k, Avoids W e k) := by
  unfold nbe.View.view_node at hnv
  obtain ⟨p, hp, hnv⟩ := bind_eq_ok hnv
  obtain ⟨nd, hnd, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hNat, hBa, hStr⟩ := hw.packed vw e p hvw hp
  unfold scope_backend.PackedNode.decode_view at hnv
  cases hk : p.kind with
  | Bound =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, fun _ h => by cases h; exact hB hk,
      by simp, by simp, by simp, by simp, by simp, fun h _ _ _ _ _ => absurd rfl (h _)⟩
  | Free =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    have hndEq := hF hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .free hnd⟩
  | «Sort» =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    have hndEq := hS hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .sort hnd⟩
  | Const =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨us, hndEq, _, _⟩ := hC hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .const hnd⟩
  | App =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, fun _ _ h => by cases h; exact hA hk,
      by simp, by simp, by simp, by simp, fun _ h _ _ _ _ => absurd rfl (h _ _)⟩
  | Lam =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, by simp, fun _ _ h => by cases h; exact hL hk,
      by simp, by simp, by simp, fun _ _ h _ _ _ => absurd rfl (h _ _)⟩
  | Pi =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, by simp, by simp, fun _ _ h => by cases h; exact hP hk,
      by simp, by simp, fun _ _ _ h _ _ => absurd rfl (h _ _)⟩
  | Let =>
    rw [hk] at hnv
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v0, hv0, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b0, hb0, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    obtain ⟨v, b, hndEq, hex⟩ := hLet hk
    have harrEx : nbe.View.impl.extra vw p.b = ok arr := harr
    obtain ⟨h0, h1⟩ := hex arr harrEx
    have hv0' : arr.val[0]? = some v0 := array_index_usize_eq_ke hv0
    have hb0' : arr.val[1]? = some b0 := array_index_usize_eq_ke hb0
    cases Option.some.inj (h0.symm.trans hv0')
    cases Option.some.inj (h1.symm.trans hb0')
    exact ⟨nd, hnd, by simp, by simp, by simp, by simp, fun _ _ _ h => by cases h; exact hndEq,
      by simp, fun _ _ _ _ h _ => absurd rfl (h _ _ _)⟩
  | Proj =>
    rw [hk] at hnv
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨t0, ht0, hnv⟩ := bind_eq_ok hnv
    obtain ⟨i0, hi0, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    obtain ⟨t, idx, hndEq, hex⟩ := hPr hk
    have harrEx : nbe.View.impl.extra vw p.b = ok arr := harr
    obtain ⟨h0, h1⟩ := hex arr harrEx
    have ht0' : arr.val[0]? = some t0 := array_index_usize_eq_ke ht0
    have hi0' : arr.val[1]? = some i0 := array_index_usize_eq_ke hi0
    cases Option.some.inj (h0.symm.trans ht0')
    cases Option.some.inj (h1.symm.trans hi0')
    exact ⟨nd, hnd, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ h => by cases h; exact hndEq, fun _ _ _ _ _ h => absurd rfl (h _ _ _)⟩
  | Nat =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨bv, hndEq, _⟩ := hNat hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .nat hnd⟩
  | ByteArray =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨bs, hndEq, _⟩ := hBa hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .byteArray hnd⟩
  | Str =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨st, hndEq, _⟩ := hStr hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .str hnd⟩

end Layered.Nbe.Physical
