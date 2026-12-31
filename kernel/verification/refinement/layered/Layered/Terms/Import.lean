import Layered.Terms.Abstract
import Layered.Terms.Builders

/-!
# Checked Node Writes (`term.rs`: `import_node_with_hints`)

The NDJSON reader builds expression nodes with `Terms::import_node_with_hints`, which is
`Storage::import`: `Storage::node` on a node whose universe levels lie in the level arena, sharing
leaves through the hint table when asked to. It keeps the store invariant and returns a handle
decoding to the node's raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- Both typed builders validate the levels and use the same storage operation.
The flag controls lookup and insertion in the hint chains, not the reading of a cell. -/
def NodeWrite (t : term.Terms) (nd : expr_ast.Node) (i : U32) (t' : term.Terms)
    (hints : Bool) : Prop :=
  t' = { t with scope := t'.scope } ∧
  ∃ len leaf, verified_arena.Arena.len t.u.levels = ok len ∧
    verified_leaf_scope.levels_before nd len = ok true ∧
    verified_leaf_scope.parameters nd t.u.levels = ok leaf ∧
    scope_backend.Storage.node t.scope nd leaf hints = ok (some i, t'.scope)

theorem node_write {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = ok (i, t')) : NodeWrite t nd i t' true := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, sc⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi
  | some j =>
    simp only [core.option.Option.expect] at hi
    cases Result.ok_injective hi
    unfold scope_backend.Storage.construct at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      exact ⟨rfl, len, leaf, hlen, hbt ▸ hb, hleaf, hc⟩
    · cases Result.ok_injective hc

theorem append_write {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.import_node_with_hints t nd false = ok (i, t')) : NodeWrite t nd i t' false := by
  unfold term.Terms.import_node_with_hints at h
  obtain ⟨⟨o, sc⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi
  | some j =>
    simp only [core.option.Option.expect] at hi
    cases Result.ok_injective hi
    unfold scope_backend.Storage.import at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      exact ⟨rfl, len, leaf, hlen, hbt ▸ hb, hleaf, hc⟩
    · cases Result.ok_injective hc

theorem NodeWrite.store {t t' : term.Terms} {nd : expr_ast.Node} {i : U32} {hints : Bool}
    (write : NodeWrite t nd i t' hints) (hok : StoreOK t.u.levels t.scope) :
    StoreOK t'.u.levels t'.scope ∧ t'.u = t.u ∧ NodeSpec t.scope nd (some i, t'.scope) := by
  obtain ⟨shape, len, leaf, hlen, hb, hleaf, hc⟩ := write
  have hu : t'.u = t.u := by rw [shape]
  refine ⟨?_, hu, storage_node_spec hok.terms.store hc⟩
  rw [hu]
  have hin := levels_before_true hb
  rw [arena_len_of_bounded hok.terms.levelsWF.bounded hlen] at hin
  exact (storage_node_store_ok hok (fun hf => parameters_false (hf ▸ hleaf)) hin hc).1

/-- The free-variable table stays canonical even when hint lookups are disabled. -/
theorem append_free {t t' : term.Terms} {var i : U32}
    (h : term.Terms.import_node_with_hints t (.Free var) false = ok (i, t')) :
    scope_backend.Storage.free_variable t.scope var = ok (some i, t'.scope) := by
  obtain ⟨_, _, _, _, _, _, hc⟩ := append_write h
  exact hc

theorem append_keeps_hints {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.import_node_with_hints t nd false = ok (i, t')) :
    KeepsHints t.scope t'.scope := by
  obtain ⟨_, _, _, _, _, _, hc⟩ := append_write h
  unfold scope_backend.Storage.node at hc
  split at hc
  · exact free_variable_hints hc
  · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    split at hc
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hc
      obtain ⟨⟨o, sc⟩, hi, hc⟩ := bind_eq_ok hc
      have hk := try_push_inline_hints hi
      obtain ⟨sm, hs, hc⟩ := bind_eq_ok hc
      cases o with
      | none =>
        obtain ⟨⟨o', sc'⟩, hp, hs⟩ := bind_eq_ok hs
        cases o' <;> cases Result.ok_injective hs <;> cases Result.ok_injective hc
        exact hk.trans (push_node_slow_hints hp)
      | some o' =>
        cases o' <;> cases Result.ok_injective hs <;> cases Result.ok_injective hc
        exact hk
    · cases Result.ok_injective hc

end Layered.Terms
