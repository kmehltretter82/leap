module

public import LeapRefinement.Terms.Subst

/-!
# Node Equality, Acyclicity (`children_before`), and Metadata Shape Soundness

Pin-independent and `EndStatement`-independent proofs for:
- `verified_node_eq.children_before` (topological acyclicity: every child expression handle is
  strictly less than `length`).
- `verified_metadata.shape` (exact correspondence with `ScopeStoreContract.shape_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Refinement.Terms

/-- Exact structural equality relation on two `expr_ast.Node` values (observing `UniverseArgs`
via `UniverseArgs.toList`, `BigUint` via `.val`, and `String` via exact equality). -/
def NodeSame : expr_ast.Node → expr_ast.Node → Prop
  | .Bound a, .Bound b => a = b
  | .Free a, .Free b => a = b
  | .«Sort» a, .«Sort» b => a = b
  | .Const a x, .Const b y => a = b ∧ UniverseArgs.toList x = UniverseArgs.toList y
  | .App a b, .App c d => a = c ∧ b = d
  | .Lam a b n i, .Lam c d m j => a = c ∧ b = d ∧ n = m ∧ i = j
  | .Pi a b n i, .Pi c d m j => a = c ∧ b = d ∧ n = m ∧ i = j
  | .Let a v b n nd, .Let c w d m other => a = c ∧ v = w ∧ b = d ∧ n = m ∧ nd = other
  | .Proj n i a, .Proj m j b => n = m ∧ i = j ∧ a = b
  | .Nat a, .Nat b => a.val = b.val
  | .Str a, .Str b => a = b
  | .ByteArray a, .ByteArray b => a = b
  | _, _ => False

private theorem byteArray_toList_loop_eq (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq b 0 []

/-! ### `verified_node_eq.children_before` topological acyclicity -/

/-- Every child expression handle referenced by `node` is strictly less than `bound`. -/
def NodeChildrenBefore (node : expr_ast.Node) (bound : Nat) : Prop :=
  match node with
  | .App a b | .Lam a b _ _ | .Pi a b _ _ => a.val < bound ∧ b.val < bound
  | .Let a v b _ _ => a.val < bound ∧ v.val < bound ∧ b.val < bound
  | .Proj _ _ a => a.val < bound
  | _ => True

theorem children_before_spec {node : expr_ast.Node} {length : Usize}
    (h : verified_node_eq.children_before node length = ok true) :
    NodeChildrenBefore node length.val := by
  unfold verified_node_eq.children_before at h
  cases node <;>
    simp only [lift, bind_ok, NodeChildrenBefore] at h ⊢
  · rename_i a b
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a b _ _
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a b _ _
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a v b _ _
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : UScalar.cast .Usize v < length
      · simp only [h2, ↓reduceIte, bind_ok] at h
        have h3 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
        exact ⟨by simpa [U32.cast_Usize_val_eq] using h1,
               by simpa [U32.cast_Usize_val_eq] using h2,
               by simpa [U32.cast_Usize_val_eq] using h3⟩
      · simp only [h2, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
    · simp only [h1, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
  · rename_i n i a
    have h1 : UScalar.cast .Usize a < length := by simpa using Result.ok_injective h
    simpa [U32.cast_Usize_val_eq] using h1

/-! ### `verified_metadata.shape` soundness -/

theorem metadata_shape_spec {nodes : Nat → Option expr_ast.Node} {e : U32} {nd : expr_ast.Node}
    {t : RawTerm} {sh : scope_store.Shape}
    (hcell : nodes e.val = some nd)
    (hden : RawTermDenotes nodes e t)
    (hsh : verified_metadata.shape nd e = ok sh) :
    match sh with
    | .Bound i => t = .bound i.val
    | .Rigid _ => t.maxBound = 0
    | .App a b => ∃ ta tb, t = .app ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Bind true a b _ _ => ∃ ta tb, t = .lam ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Bind false a b _ _ => ∃ ta tb, t = .pi ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Let a v b _ nd => ∃ ta tv tb, t = .letE ta tv tb nd ∧
        RawTermDenotes nodes a ta ∧ RawTermDenotes nodes v tv ∧ RawTermDenotes nodes b tb
    | .Proj n idx a => ∃ ta, t = .proj n idx ta ∧ RawTermDenotes nodes a ta := by
  unfold verified_metadata.shape at hsh
  cases hden with
  | bound hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | free hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | sort hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | const hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | app hn hf ha =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, hf, ha⟩
  | lam hn ht hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, ht, hb⟩
  | pi hn ht hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, ht, hb⟩
  | letE hn ht hv hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, _, rfl, ht, hv, hb⟩
  | proj hn hs =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, rfl, hs⟩
  | natLit hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | strLit hn | byteArrayLit hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl

end Leap.Refinement.Terms
