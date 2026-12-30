import Layered.Nbe.WorldMono
import Layered.Nbe.LookupPeelBE

/-! # Conservative support for the first 64 bindings -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe.Physical

/-- Only zeroes provide information. A saturated bit may retain an unused binding. -/
def WordCovers (W : World) (e : U32) (bits : Nat) : Prop :=
  ∀ i, i < 64 → bits.testBit i = false → Avoids W e i

/-- The binder body contributes its support one position higher. -/
def BodyCovers (W : World) (body : U32) (bits : Nat) : Prop :=
  ∀ i, i < 64 → bits.testBit i = false → Avoids W body (i + 1)

variable {W : World} {root e a b v : U32} {bits extra : Nat}

theorem WordCovers.mono_world {W' : World} (h : WordCovers W e bits) (ext : WorldExtends W W') :
    WordCovers W' e bits :=
  fun i hi hz => (h i hi hz).mono_world ext

theorem WordCovers.or_right (h : WordCovers W e bits) : WordCovers W e (bits ||| extra) := by
  intro i hi hz
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hz
  exact h i hi hz.1

theorem WordCovers.bound {j : U32} (hn : W.node e = some (.Bound j))
    (hbit : j.val < 64 → bits.testBit j.val = true) : WordCovers W e bits := by
  intro i hi hz
  apply Avoids.bound hn
  rintro rfl
  rw [hbit hi] at hz
  contradiction

theorem WordCovers.checked_bound {j : U32} {shifted : Option U64}
    (hn : W.node e = some (.Bound j))
    (run : core.num.U64.checked_shl 1#u64 j = Result.ok shifted) :
    WordCovers W e (shifted.getD 0#u64).val := by
  apply WordCovers.bound hn
  intro hi
  unfold core.num.U64.checked_shl at run
  rw [ite_eq_left hi] at run
  cases Result.ok_injective run
  change (U64.wrapping_shl 1#u64 j).val.testBit j.val = true
  rw [u64_shift_one_val hi, Nat.testBit_two_pow, decide_eq_true rfl]

theorem WordCovers.of_mask (exactMask : ∀ i, (i < 64 ∧ bits.testBit i = true) ↔ ¬ Avoids W e i) :
    WordCovers W e bits := by
  intro i hi hz
  by_contra used
  exact Bool.false_ne_true (hz.symm.trans ((exactMask i).mpr used).2)

theorem WordCovers.shift (h : WordCovers W b bits)
    (htop : extra.testBit 63 = false → Avoids W b 64) :
    BodyCovers W b ((bits >>> 1) ||| extra) := by
  intro i hi hz
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftRight] at hz
  by_cases hlast : i = 63
  · subst i
    exact htop hz.2
  · exact h (i + 1) (by omega) (by simpa only [Nat.add_comm] using hz.1)

/-- The continuation is valid for *any* covering result of a visit, including a cached
word. A finish must certify the isolated accumulator before merging the saved siblings. -/
def ScanOK (W : World) (root : U32) : List nbe.wide.Step → Nat → Prop
  | [], bits => WordCovers W root bits
  | .Visit e :: rest, bits =>
      ∀ word, WordCovers W e word → ScanOK W root rest (bits ||| word)
  | .Shift b :: rest, bits =>
      WordCovers W b bits ∧ ∀ word, BodyCovers W b word → ScanOK W root rest word
  | .Finish e saved :: rest, bits =>
      WordCovers W e bits ∧ ScanOK W root rest (bits ||| saved.val)

namespace ScanOK

variable {rest : List nbe.wide.Step} {saved : U64}

theorem start (W : World) (root : U32) : ScanOK W root [.Visit root] 0 := by
  intro word hw
  change WordCovers W root (0 ||| word)
  simpa only [Nat.zero_or] using hw

theorem finish (h : ScanOK W root (.Visit e :: rest) saved.val) (hw : WordCovers W e bits) :
    ScanOK W root (.Finish e saved :: rest) bits := by
  refine ⟨hw, ?_⟩
  rw [Nat.or_comm]
  exact h bits hw

theorem shift {word loose : U64} (h : ScanOK W root (.Shift b :: rest) word.val)
    (bound : ∀ i, loose.val ≤ i → Avoids W b i) :
    ScanOK W root rest ((UScalar.wrapping_shr_IScalar word 1#i32) |||
      UScalar.wrapping_shl_IScalar (core.convert.num.FromU64Bool.from (decide (loose > 64#u64))) 63#i32).val := by
  rw [UScalar.val_or]
  have low : (UScalar.wrapping_shr_IScalar word 1#i32).val = word.val >>> 1 := by
    change (UScalar.wrapping_shr_IScalar word 1#i32).bv.toNat = _
    rw [UScalar.wrapping_shr_IScalar_bv_eq]
    rfl
  rw [low]
  obtain ⟨cover, next⟩ := h
  apply next
  apply cover.shift
  intro clear
  apply bound
  by_contra above
  have large : loose > 64#u64 := Nat.lt_of_not_ge above
  rw [decide_eq_true large] at clear
  exact (by decide : (UScalar.wrapping_shl_IScalar
    (core.convert.num.FromU64Bool.from true) 63#i32).val.testBit 63 ≠ false) clear

theorem app (h : ScanOK W root (.Visit e :: rest) saved.val)
    (hn : W.node e = some (.App a b)) :
    ScanOK W root (.Visit b :: .Visit a :: .Finish e saved :: rest) 0 := by
  intro wb hb wa ha
  apply finish h
  intro i hi hz
  rw [Nat.zero_or, Nat.testBit_or, Bool.or_eq_false_iff] at hz
  exact .app hn (ha i hi hz.2) (hb i hi hz.1)

theorem binder (h : ScanOK W root (.Visit e :: rest) saved.val)
    {nm info} (hn : W.node e = some (.Lam a b nm info) ∨ W.node e = some (.Pi a b nm info)) :
    ScanOK W root (.Visit b :: .Shift b :: .Visit a :: .Finish e saved :: rest) 0 := by
  intro wb hb
  refine ⟨by simpa only [Nat.zero_or] using hb, ?_⟩
  intro body hbody wa ha
  apply finish h
  intro i hi hz
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hz
  have hd := ha i hi hz.2
  have hu := hbody i hi hz.1
  rcases hn with hl | hp
  · exact .lam hl hd hu
  · exact .pi hp hd hu

theorem letE (h : ScanOK W root (.Visit e :: rest) saved.val)
    {nm nd} (hn : W.node e = some (.Let a v b nm nd)) :
    ScanOK W root (.Visit b :: .Shift b :: .Visit v :: .Visit a :: .Finish e saved :: rest) 0 := by
  intro wb hb
  refine ⟨by simpa only [Nat.zero_or] using hb, ?_⟩
  intro body hbody wv hv wa ha
  apply finish h
  intro i hi hz
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_or, Bool.or_eq_false_iff] at hz
  exact .letE hn (ha i hi hz.2) (hv i hi hz.1.2) (hbody i hi hz.1.1)

theorem proj {n f : U32} (h : ScanOK W root (.Visit e :: rest) saved.val)
    (hn : W.node e = some (.Proj n f a)) :
    ScanOK W root (.Visit a :: .Finish e saved :: rest) 0 := by
  intro wa ha
  apply finish h
  intro i hi hz
  rw [Nat.zero_or] at hz
  exact .proj hn (ha i hi hz)

end ScanOK
end Layered.Nbe.Physical
