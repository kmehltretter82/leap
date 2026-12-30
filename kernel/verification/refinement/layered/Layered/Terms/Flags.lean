import Kernel.Funs

/-! # Packed free bounds, binder annotations and polymorphism -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Terms

theorem flag_poly_eq : scope_backend.FLAG_POLY = ok 1#u8 := by unfold scope_backend.FLAG_POLY; rfl

theorem free_sat_val : scope_backend.FREE_SAT = 31#u8 := by unfold scope_backend.FREE_SAT; rfl

theorem free_shift_val : scope_backend.FREE_SHIFT = 3#u8 := by unfold scope_backend.FREE_SHIFT; rfl

private theorem u8_ext {x y : U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

/-- A flags byte packs a free bound below 32 above the two binder bits and the polymorphism bit. -/
theorem pack_toNat (x c : BitVec 8) (hx : x.toNat < 32) (hc : c.toNat < 8) :
    ((x.shiftLeft 3) ||| c).toNat = 8 * x.toNat + c.toNat := by
  change ((x <<< 3) ||| c).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (show x.toNat <<< 3 < 2 ^ 8 by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 3) (show c.toNat < 2 ^ 3 by omega), Nat.shiftLeft_eq]
  omega

theorem pack_shr (x c : BitVec 8) (hx : x.toNat < 32) (hc : c.toNat < 8) :
    ((x.shiftLeft 3) ||| c).ushiftRight 3 = x := by
  apply BitVec.eq_of_toNat_eq
  change (((x.shiftLeft 3) ||| c) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, pack_toNat x c hx hc, Nat.shiftRight_eq_div_pow]
  omega

theorem pack_low (x c : BitVec 8) (hx : x.toNat < 32) (hc : c.toNat < 2) :
    (((x.shiftLeft 3) ||| c) &&& 1#8 = 0#8) ↔ c = 0#8 := by
  have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
  have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, pack_toNat x c hx (by omega), h1, h0, Nat.and_one_is_mod] at this
    exact BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  · intro h
    subst h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, pack_toNat x 0#8 hx (by rw [h0]; omega), h1, h0, Nat.and_one_is_mod]
    omega

private theorem flag_bits (x c : BitVec 8) (hx : x < 31) (hc : c = 0#8 ∨ c = 1#8) :
    ((x.shiftLeft 3) ||| c).ushiftRight 3 = x ∧ ((((x.shiftLeft 3) ||| c) &&& 1#8 = 0#8) ↔ c = 0#8) := by
  have hx' : x.toNat < 32 := by rw [BitVec.lt_def] at hx; simp at hx; omega
  have hc' : c.toNat < 2 := by rcases hc with rfl | rfl <;> decide
  exact ⟨pack_shr x c hx' (by omega), pack_low x c hx' hc'⟩

/-- `PackedNode::pack_flags`: the inline free bound is the free bound below `FREE_SAT` and
saturates at or above it; the low bit is the polymorphism flag. -/
theorem pack_flags_spec {poly : Bool} {free : U32} {fl : U8}
    (h : scope_backend.PackedNode.pack_flags poly free = ok fl) :
    (free.val < 31 → UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT < scope_backend.FREE_SAT ∧
      (UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT).val = free.val) ∧
    (31 ≤ free.val → ¬ UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT < scope_backend.FREE_SAT) ∧
    ((fl &&& 1#u8) = 0#u8 ↔ poly = false) := by
  unfold scope_backend.PackedNode.pack_flags at h
  simp only [lift, bind_ok, free_sat_val, free_shift_val] at h
  simp only [free_sat_val, free_shift_val]
  have hsatVal : (core.convert.num.FromU32U8.from 31#u8).val = 31 := by
    rw [core.convert.num.FromU32U8.from_val_eq]; rfl
  split at h
  · rename_i hge
    have hge' : 31 ≤ free.val := by
      have := (UScalar.le_equiv _ _).mp hge
      omega
    cases Result.ok_injective h
    refine ⟨fun hlt => absurd hge' (by omega), fun _ => ?_, ?_⟩
    · cases poly <;> decide
    · cases poly <;> decide
  · rename_i hlt
    have hlt' : free.val < 31 := by
      have : ¬ (core.convert.num.FromU32U8.from 31#u8).val ≤ free.val := fun hle =>
        hlt ((UScalar.le_equiv _ _).mpr hle)
      omega
    cases Result.ok_injective h
    have h1 : (3#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 3 := by decide
    have hxv : (UScalar.cast .U8 free).val = free.val := by
      change (BitVec.setWidth 8 free.bv).toNat = free.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change free.val < _; omega)
    have hx : (UScalar.cast .U8 free).bv < 31#8 := by
      rw [BitVec.lt_def]
      change (UScalar.cast .U8 free).val < 31
      omega
    have hc : (core.convert.num.FromU8Bool.from poly).bv = 0#8 ∨
        (core.convert.num.FromU8Bool.from poly).bv = 1#8 := by
      cases poly
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨hshr, hlow⟩ := flag_bits _ _ hx hc
    have hfree : UScalar.wrapping_shr_UScalar
        (UScalar.wrapping_shl_UScalar (UScalar.cast .U8 free) 3#u8 ||| core.convert.num.FromU8Bool.from poly)
        3#u8 = UScalar.cast .U8 free := by
      apply u8_ext
      simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1]
      exact hshr
    refine ⟨fun _ => ⟨?_, by rw [hfree, hxv]⟩, fun hge => absurd hge (by omega), ?_⟩
    · rw [hfree, UScalar.lt_equiv, hxv]; exact hlt'
    · have hand : ∀ y : U8, (y &&& 1#u8 = 0#u8 ↔ (y &&& 1#u8).bv = 0#8) := fun y =>
        ⟨fun h => by rw [h]; rfl, fun h => u8_ext (h.trans rfl)⟩
      rw [hand]
      simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1]
      rw [show (1#u8 : U8).bv = 1#8 from rfl, hlow]
      cases poly <;> decide

/-- The three fields of the metadata byte are disjoint, including at the free-bound escape. -/
theorem binder_flags {x poly info : U8} (hx : x.val ≤ 31) (hp : poly.val < 2)
    (hi : info.val < 4) :
    let flags := UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT |||
      (poly ||| UScalar.wrapping_shl_IScalar info 1#i32)
    UScalar.wrapping_shr_UScalar flags scope_backend.FREE_SHIFT = x ∧
    (flags &&& 1#u8) = poly ∧ (UScalar.wrapping_shr_IScalar flags 1#i32 &&& 3#u8) = info := by
  let c : U8 := poly ||| UScalar.wrapping_shl_IScalar info 1#i32
  have hc : c.bv.toNat = 2 * info.val + poly.val := by
    unfold c
    change (UScalar.bv (poly ||| UScalar.wrapping_shl_IScalar info 1#i32)).toNat = _
    erw [UScalar.bv_or, UScalar.wrapping_shl_IScalar_bv_eq,
      show (1#i32 : I32).bv.toNat % UScalarTy.U8.numBits = 1 from rfl,
      BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.or_comm]
    change (info.val <<< 1) % 2 ^ 8 ||| poly.val = _
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 1) (show poly.val < 2 ^ 1 from hp), Nat.shiftLeft_eq]
    omega
  have hx' : x.bv.toNat < 32 := Nat.lt_succ_of_le hx
  have hc' : c.bv.toNat < 8 := by omega
  rw [free_shift_val]
  dsimp only
  have h3 : (3#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 3 := rfl
  have h1 : (1#i32 : I32).bv.toNat % UScalarTy.U8.numBits = 1 := rfl
  have hval := pack_toNat x.bv c.bv hx' hc'
  refine ⟨u8_ext ?_, u8_ext (BitVec.eq_of_toNat_eq ?_), u8_ext (BitVec.eq_of_toNat_eq ?_)⟩
  · simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h3]
    exact pack_shr _ _ hx' hc'
  · simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h3, BitVec.toNat_and]
    change (x.bv.shiftLeft 3 ||| (c.bv : BitVec 8)).toNat &&& 1 = poly.val
    rw [hval, Nat.and_one_is_mod]
    omega
  · simp only [UScalar.bv_and, UScalar.wrapping_shr_IScalar_bv_eq, UScalar.bv_or,
      UScalar.wrapping_shl_UScalar_bv_eq, h3, h1, BitVec.toNat_and]
    change ((x.bv.shiftLeft 3 ||| (c.bv : BitVec 8)) >>> 1).toNat &&& (2 ^ 2 - 1) = info.val
    rw [BitVec.toNat_ushiftRight, hval, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- Reading a binder annotation is independent of the two children's flags and of the
free bound, including the escape used when it is stored separately. -/
theorem inline_binder_fields {info : U8} (free children : U8) (hi : info.val < 4) :
    let flags := UScalar.wrapping_shl_UScalar free scope_backend.FREE_SHIFT |||
      ((children &&& 1#u8) ||| UScalar.wrapping_shl_IScalar info 1#i32)
    let plain := UScalar.wrapping_shl_UScalar free scope_backend.FREE_SHIFT ||| (children &&& 1#u8)
    UScalar.wrapping_shr_UScalar flags scope_backend.FREE_SHIFT =
      UScalar.wrapping_shr_UScalar plain scope_backend.FREE_SHIFT ∧
    (flags &&& 1#u8) = (plain &&& 1#u8) ∧ (UScalar.wrapping_shr_IScalar flags 1#i32 &&& 3#u8) = info := by
  have mask : ∀ b : BitVec 8, (b &&& 31#8).toNat ≤ 31 ∧ (b &&& 1#8).toNat < 2 ∧
      (b &&& 31#8) <<< 3 = b <<< 3 := by decide
  have hx : (free &&& 31#u8).val ≤ 31 := by
    change (UScalar.bv (free &&& 31#u8)).toNat ≤ 31
    rw [UScalar.bv_and]
    exact (mask free.bv).1
  have hp : (children &&& 1#u8).val < 2 := by
    change (UScalar.bv (children &&& 1#u8)).toNat < 2
    rw [UScalar.bv_and]
    exact (mask children.bv).2.1
  have he : UScalar.wrapping_shl_UScalar (free &&& 31#u8) scope_backend.FREE_SHIFT =
      UScalar.wrapping_shl_UScalar free scope_backend.FREE_SHIFT := by
    apply u8_ext
    simp only [free_shift_val, UScalar.wrapping_shl_UScalar_bv_eq, UScalar.bv_and]
    exact (mask free.bv).2.2
  have h := binder_flags hx hp hi
  have old := binder_flags hx hp (show (0#u8).val < 4 by decide)
  have hz : (children &&& 1#u8) ||| UScalar.wrapping_shl_IScalar 0#u8 1#i32 =
      (children &&& 1#u8) := by
    apply u8_ext
    simp only [UScalar.bv_or]
    exact BitVec.or_zero
  dsimp only at h old ⊢
  rw [he] at h old
  rw [hz] at old
  exact ⟨h.1.trans old.1.symm, h.2.1.trans old.2.1.symm, h.2.2⟩

theorem inline_binder_info {info : U8} (free children : U8) (hi : info.val < 4) :
    let flags := UScalar.wrapping_shl_UScalar free scope_backend.FREE_SHIFT |||
      ((children &&& 1#u8) ||| UScalar.wrapping_shl_IScalar info 1#i32)
    UScalar.wrapping_shr_IScalar flags 1#i32 &&& 3#u8 = info :=
  (inline_binder_fields free children hi).2.2

/-- Slow packing adds the annotation after computing the metadata flags. -/
theorem pack_flags_insert {poly : Bool} {free : U32} {fl info : U8}
    (h : scope_backend.PackedNode.pack_flags poly free = ok fl) (hi : info.val < 4) :
    let out := fl ||| UScalar.wrapping_shl_IScalar info 1#i32
    UScalar.wrapping_shr_UScalar out scope_backend.FREE_SHIFT =
      UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT ∧
    (out &&& 1#u8) = (fl &&& 1#u8) ∧ (UScalar.wrapping_shr_IScalar out 1#i32 &&& 3#u8) = info := by
  let c := core.convert.num.FromU8Bool.from poly
  have hp : c.val < 2 := by cases poly <;> decide
  have hform : ∃ x : U8, x.val ≤ 31 ∧ fl = UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT ||| c := by
    unfold scope_backend.PackedNode.pack_flags at h
    simp only [lift, bind_ok, free_sat_val] at h
    split at h
    · exact ⟨31#u8, by decide, (Result.ok_injective h).symm⟩
    · rename_i hlt
      refine ⟨UScalar.cast .U8 free, ?_, (Result.ok_injective h).symm⟩
      have hfree : free.val < 31 := Nat.lt_of_not_ge (fun hge => hlt ((UScalar.le_equiv _ _).mpr hge))
      change (BitVec.setWidth 8 free.bv).toNat ≤ 31
      rw [BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_lt hfree)
  obtain ⟨x, hx, rfl⟩ := hform
  have hassoc (a b c : U8) : (a ||| b) ||| c = a ||| (b ||| c) := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_or, Nat.or_assoc]
  have hzero : (c ||| UScalar.wrapping_shl_IScalar 0#u8 1#i32) = c := by
    unfold c
    cases poly <;> decide
  have old := binder_flags hx hp (show (0#u8).val < 4 by decide)
  dsimp only at old ⊢
  rw [hzero] at old
  rw [hassoc, old.1, old.2.1]
  exact binder_flags hx hp hi

/-- A projection drops the subject's binder information without changing its metadata. -/
theorem projection_flags (f : U8) :
    UScalar.wrapping_shr_UScalar (f &&& (~~~ 6#u8)) scope_backend.FREE_SHIFT =
      UScalar.wrapping_shr_UScalar f scope_backend.FREE_SHIFT ∧
    ((f &&& (~~~ 6#u8)) &&& 1#u8) = (f &&& 1#u8) ∧
    (UScalar.wrapping_shr_IScalar (f &&& (~~~ 6#u8)) 1#i32 &&& 3#u8) = 0#u8 := by
  have bits : ∀ b : BitVec 8,
      (b &&& 249#8).ushiftRight 3 = b.ushiftRight 3 ∧
      ((b &&& 249#8) &&& 1#8) = (b &&& 1#8) ∧
      ((b &&& 249#8).ushiftRight 1 &&& 3#8) = 0#8 := by decide
  rw [free_shift_val]
  refine ⟨u8_ext ?_, u8_ext ?_, u8_ext ?_⟩ <;>
    simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.wrapping_shr_IScalar_bv_eq, UScalar.bv_and]
  · exact (bits f.bv).1
  · exact (bits f.bv).2.1
  · exact (bits f.bv).2.2

end Layered.Terms
