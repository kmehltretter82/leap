import Layered.Nbe.Physical.RegionIntern

/-! # Retaining valid entries through radix splits -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

/-- Validity for an arbitrary payload interpretation. This applies both to
the word map and to the sparse-frame index. -/
def WordsOK (P : U64 → U64 → Prop) (tree : nbe.wide.Words) : Prop :=
  ∀ k v, WordsHas k v tree → P k v

namespace WordsOK

variable {P : U64 → U64 → Prop}
    {m m' : std.collections.hash.map.HashMap U64 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {children : Array nbe.wide.Words 16#usize} {child : nbe.wide.Words} {i : Usize}

theorem empty (h : m.contents.entries = []) : WordsOK P (.Leaf m) := by
  intro k v entry
  cases entry with
  | leaf mem => rw [h] at mem; cases mem

theorem eq_word : KernelModel.EqSpec core.cmp.EqU64 := fun x y => by
  by_cases h : x = y <;> simp [core.cmp.impls.PartialEqU64.eq, h]

theorem lookup {k v : U64} (valid : WordsOK P (.Leaf m))
    (read : std.collections.hash.map.HashMap.get core.cmp.EqU64 U64.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U64) U64.Insts.CoreHashHash core.cmp.EqU64 m k = ok (some v)) : P k v := by
  obtain ⟨_, rfl, mem⟩ := hashmap_get_some_mem (view := id) ⟨fun _ => rfl, eq_word⟩ read
  exact valid _ _ (.leaf mem)

/-- Redistributing a leaf needs only membership in the original bucket.
The order chosen by the iterator and the destination capacities are immaterial. -/
theorem split_entries {xs : List (U64 × U64)} (valid : WordsOK P (.Leaf m))
    (order : xs.Perm m.contents.entries) : ∀ k v, (k, v) ∈ xs → P k v :=
  fun k v mem => valid k v (.leaf (order.mem_iff.mp mem))

theorem iter {it : std.collections.hash.map.Iter U64 U64}
    (valid : WordsOK P (.Leaf m)) (run : std.collections.hash.map.HashMap.iter m = ok it) :
    ∀ k v, (k, v) ∈ it.remaining → P k v := by
  unfold std.collections.hash.map.HashMap.iter at run
  cases Result.ok_injective run
  exact valid.split_entries (KernelModel.mapOrder_perm m)

theorem insert {H : Type} {eq : core.cmp.Eq U64} {build : core.hash.BuildHasher rustc_hash.FxBuildHasher H}
    {hash : core.hash.Hash U64} {old : Option U64} {k v : U64}
    (valid : WordsOK P (.Leaf m)) (item : P k v) (law : KernelModel.EqSpec eq)
    (run : std.collections.hash.map.HashMap.insert eq hash build m k v = ok (old, m')) :
    WordsOK P (.Leaf m') := by
  intro k' v' entry
  cases entry with
  | leaf mem =>
    rcases hashmap_insert_entries_mem law run k' v' mem with ⟨rfl, rfl⟩ | rest
    · exact item
    · exact valid _ _ (.leaf rest)

theorem descend (valid : WordsOK P (.Branch children)) (mem : child ∈ children.val) :
    WordsOK P child :=
  fun _ _ h => valid _ _ (.branch mem h)

private theorem init_children {F : Type} (fn : core.ops.function.FnMut F Usize nbe.wide.Words)
    (makes : ∀ f i t g, fn.call_mut f i = ok (t, g) → WordsOK P t)
    (xs : List Usize) (f : F) (ys : {ys : List nbe.wide.Words // ys.length = xs.length})
    (run : StdModel.mapList fn xs f = ok ys) : ∀ t ∈ ys.val, WordsOK P t := by
  induction xs generalizing f with
  | nil =>
    rw [StdModel.mapList] at run
    cases Result.ok_injective run
    exact fun _ h => nomatch h
  | cons i xs ih =>
    rw [StdModel.mapList] at run
    obtain ⟨⟨t, g⟩, make, rest⟩ := bind_eq_ok run
    obtain ⟨ts, more, done⟩ := bind_eq_ok rest
    cases Result.ok_injective done
    intro x h
    rcases List.mem_cons.mp h with rfl | tail
    · exact makes _ _ _ _ make
    · exact ih g ts more x tail

theorem split_empty {F : Type} {fn : core.ops.function.FnMut F Usize nbe.wide.Words} {f : F}
    (makes : ∀ f i t g, fn.call_mut f i = ok (t, g) → WordsOK P t)
    (run : core.array.from_fn 16#usize fn f = ok children) : WordsOK P (.Branch children) := by
  unfold core.array.from_fn at run
  obtain ⟨ts, mapped, done⟩ := bind_eq_ok run
  cases Result.ok_injective done
  intro k v entry
  cases entry with
  | branch mem nested =>
    rw [Array.from_val] at mem
    exact init_children fn makes _ _ ts mapped _ mem _ _ nested

theorem update {back : nbe.wide.Words → Array nbe.wide.Words 16#usize}
    (valid : WordsOK P (.Branch children))
    (run : Array.index_mut_usize children i = ok (child, back)) :
    WordsOK P child ∧ ∀ next, WordsOK P next → WordsOK P (.Branch (back next)) := by
  have lt : i.val < children.val.length := by
    unfold Array.index_mut_usize Array.index_usize at run
    by_contra ge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt ge)] at run
  have spec := Array.index_mut_usize_spec children i lt
  rw [run, WP.spec_ok] at spec
  refine ⟨valid.descend (spec.1 ▸ List.getElem_mem lt), ?_⟩
  intro next new k v entry
  cases entry with
  | branch mem nested =>
    rw [spec.2, Array.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with prev | rfl
    · exact valid _ _ (.branch prev nested)
    · exact new _ _ nested

theorem put {k v : U64} {u u' : nbe.wide.Usage}
    (valid : WordsOK P (.Leaf m)) (item : P k v)
    (run : nbe.wide.put m k v u = ok (m', u')) : WordsOK P (.Leaf m') := by
  unfold nbe.wide.put at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, next⟩, written, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  have invariant := valid.insert item eq_word written
  iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact invariant

private theorem get_loop :
    ∀ (node : nbe.wide.Words) (bits : U64), WordsOK P node →
      nbe.wide.Words.get_loop node bits = ok m → WordsOK P (.Leaf m) := by
  partial_induct nbe.wide.Words.get_loop
  intro rec ih node bits valid run
  cases node with
  | Leaf map =>
    cases Result.ok_injective run
    exact valid
  | Branch children =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨i, _, run⟩ := bind_eq_ok run
    obtain ⟨child, read, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    have mem : child ∈ children.val := by
      unfold Array.index_usize at read
      cases h : children.val[i.val]? with
      | none => simp [h] at read
      | some x =>
        simp [h] at read
        exact read ▸ List.mem_of_getElem? h
    exact ih _ _ (valid.descend mem) run

theorem get {tree : nbe.wide.Words} {k v : U64} (valid : WordsOK P tree)
    (run : nbe.wide.Words.get tree k = ok (some v)) : P k v := by
  unfold nbe.wide.Words.get at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, found, run⟩ := bind_eq_ok run
  obtain ⟨_, read, run⟩ := bind_eq_ok run
  unfold core.option.OptionShared0T.copied at run
  cases Result.ok_injective run
  exact (get_loop _ _ valid found).lookup read

private abbrev Iterator := core.iter.adapters.enumerate.Enumerate (std.collections.hash.map.Iter U64 U64)

theorem next {it it' : Iterator} {k v : U64} {idx : Usize}
    (items : ∀ a b, (a, b) ∈ it.iter.remaining → P a b)
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next
      (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
      U64 U64) it = ok (some (idx, k, v), it')) :
    P k v ∧ ∀ a b, (a, b) ∈ it'.iter.remaining → P a b := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨value, tail⟩, step, run⟩ := bind_eq_ok run
  change std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    it.iter = ok (value, tail) at step
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at step
  cases h : it.iter.remaining with
  | nil =>
    rw [h] at step
    cases Result.ok_injective step
    cases Result.ok_injective run
  | cons pair xs =>
    rw [h] at step items
    cases Result.ok_injective step
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨items _ _ (.head _), fun a b mem => items a b (.tail _ mem)⟩

private theorem redistribute {key mask : U64} {steps entries shift : U32}
    {old i : Usize} {i1 i2 : U32} :
    ∀ (it : Iterator) (u : nbe.wide.Usage) (budget : limits.Budget) (arr : Array nbe.wide.Words 16#usize)
      (u' : nbe.wide.Usage) (b' : limits.Budget) (out : Array nbe.wide.Words 16#usize),
      (∀ a b, (a, b) ∈ it.iter.remaining → P a b) → WordsOK P (.Branch arr) →
      nbe.wide.Words.insert_loop0_loop0 it key mask steps entries u budget shift m old arr i i1 i2 =
        ok (.inl (u', b', out)) → WordsOK P (.Branch out) := by
  partial_induct nbe.wide.Words.insert_loop0_loop0
  intro rec ih it u budget arr u' b' out items valid run
  dsimp only at run
  obtain ⟨⟨value, tail⟩, step, run⟩ := bind_eq_ok run
  cases value with
  | none =>
    cases Result.ok_injective run
    exact valid
  | some pair =>
    obtain ⟨idx, k, v⟩ := pair
    obtain ⟨item, rest⟩ := next items step
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨s, check, run⟩ := bind_eq_ok run
    cases s with
    | inr => cases Result.ok_injective run
    | inl pair =>
      obtain ⟨b, it'⟩ := pair
      have eq : it' = tail := by
        split at check
        · obtain ⟨⟨r, _⟩, _, check⟩ := bind_eq_ok check
          cases r <;> cases Result.ok_injective check
          rfl
        · cases Result.ok_injective check; rfl
      subst it'
      iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨child, back⟩, idxRun, run⟩ := bind_eq_ok run
      obtain ⟨sub, plug⟩ := valid.update idxRun
      cases child with
      | Branch => simp at run
      | Leaf dest =>
        obtain ⟨⟨_, _⟩, written, run⟩ := bind_eq_ok run
        exact ih _ _ _ _ _ _ _ rest (plug _ (sub.put item written)) run

theorem initial {tree : nbe.wide.Words}
    (run : nbe.wide.Words.Insts.CoreDefaultDefault.default = ok tree) : WordsOK P tree := by
  unfold nbe.wide.Words.Insts.CoreDefaultDefault.default at run
  obtain ⟨_, fresh, run⟩ := bind_eq_ok run
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at fresh
  obtain ⟨_, _, fresh⟩ := bind_eq_ok fresh
  cases Result.ok_injective fresh
  cases Result.ok_injective run
  exact empty rfl

theorem new_children
    (run : core.array.from_fn 16#usize
      nbe.wide.Words.insert.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWords () = ok children) :
    WordsOK P (.Branch children) := by
  refine split_empty ?_ run
  intro f j t g make
  change nbe.wide.Words.insert.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWords.call_mut f j =
    ok (t, g) at make
  unfold nbe.wide.Words.insert.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWords.call_mut at make
  obtain ⟨_, fresh, make⟩ := bind_eq_ok make
  cases Result.ok_injective make
  exact initial fresh

private theorem insert_loop {key mask : U64} {entries : U32} (item : P key mask) :
    ∀ (back : nbe.wide.Words → nbe.wide.Words) (steps : U32)
      (u : nbe.wide.Usage) (budget : limits.Budget) (node : nbe.wide.Words) (shift : U32)
      (r : core.result.Result Bool (error_ast.Error error.Diagnostic)) (out : nbe.wide.Words)
      (steps' entries' : U32) (u' : nbe.wide.Usage) (b' : limits.Budget),
      (∀ next, WordsOK P next → WordsOK P (back next)) → WordsOK P node →
      nbe.wide.Words.insert_loop0 back key mask steps entries u budget node shift =
        ok (r, out, steps', entries', u', b') → WordsOK P out := by
  partial_induct nbe.wide.Words.insert_loop0
  intro rec ih back steps u budget node shift r out steps' entries' u' b' plug valid run
  dsimp only at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run; exact plug _ valid
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run; exact plug _ valid
  obtain ⟨s, stage, run⟩ := bind_eq_ok run
  have safe : match s with
    | .inl (_, _, _, arr) => WordsOK P (.Branch arr)
    | .inr (_, tree, _, _, _, _) => WordsOK P tree := by
    cases node with
    | Branch arr =>
      cases Result.ok_injective stage
      exact valid
    | Leaf map =>
      obtain ⟨_, _, stage⟩ := bind_eq_ok stage
      split at stage
      · obtain ⟨⟨_, _⟩, written, stage⟩ := bind_eq_ok stage
        obtain ⟨_, _, stage⟩ := bind_eq_ok stage
        cases Result.ok_injective stage
        exact plug _ (valid.put item written)
      obtain ⟨⟨checked, _⟩, _, stage⟩ := bind_eq_ok stage
      cases checked with
      | Err => cases Result.ok_injective stage; exact plug _ valid
      | Ok =>
        iterate 2 obtain ⟨_, _, stage⟩ := bind_eq_ok stage
        split at stage
        · obtain ⟨_, _, stage⟩ := bind_eq_ok stage
          cases Result.ok_injective stage
          exact plug _ valid
        iterate 3 obtain ⟨_, _, stage⟩ := bind_eq_ok stage
        obtain ⟨_, init, stage⟩ := bind_eq_ok stage
        obtain ⟨_, elems, stage⟩ := bind_eq_ok stage
        obtain ⟨_, enum, stage⟩ := bind_eq_ok stage
        obtain ⟨res, moved, stage⟩ := bind_eq_ok stage
        cases res with
        | inr err =>
          obtain ⟨_, _, _⟩ := err
          cases Result.ok_injective stage
          exact plug _ valid
        | inl done =>
          obtain ⟨_, _, _⟩ := done
          iterate 3 obtain ⟨_, _, stage⟩ := bind_eq_ok stage
          cases Result.ok_injective stage
          unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at enum
          cases Result.ok_injective enum
          exact redistribute _ _ _ _ _ _ _ (valid.iter elems) (new_children init) moved
  cases s with
  | inr result =>
    cases Result.ok_injective run
    exact safe
  | inl next =>
    obtain ⟨_, _, _, arr⟩ := next
    change WordsOK P (.Branch arr) at safe
    iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, index, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨sub, rebuild⟩ := safe.update index
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ (fun t h => plug _ (rebuild t h)) sub run

theorem store {key mask steps entries u budget tree r out steps' entries' u' b'}
    (valid : WordsOK P tree) (item : P key mask)
    (run : nbe.wide.Words.insert tree key mask steps entries u budget =
      ok (r, out, steps', entries', u', b')) : WordsOK P out :=
  insert_loop item id _ _ _ _ _ _ _ _ _ _ _ (fun _ h => h) valid run

end WordsOK

namespace WideCacheOK

variable {W : World} {G : Ghost} {R : Rd} {t t' : nbe.wide.WideReads}
    {u u' : nbe.wide.Usage} {b b' : limits.Budget} {e hash : U32}
    {parent f : nbe.EnvId} {mask : U64} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}

theorem fresh (run : nbe.wide.WideReads.new u = ok (t, u')) : WideCacheOK W G R (some t) := by
  unfold nbe.wide.WideReads.new at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, frames, run⟩ := bind_eq_ok run
  obtain ⟨_, words, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  intro _ eqTable; cases Option.some.inj eqTable
  exact ⟨WordsOK.initial words, WordsOK.initial frames⟩

theorem debit {okStep : Bool} (h : WideCacheOK W G R (some t))
    (run : nbe.wide.WideReads.debit t u = ok (okStep, t')) : WideCacheOK W G R (some t') := by
  unfold nbe.wide.WideReads.debit at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    intro _ eqTable; cases Option.some.inj eqTable
    exact h t rfl
  · cases Result.ok_injective run; exact h

theorem step (h : WideCacheOK W G R (some t))
    (run : nbe.wide.WideReads.step t u b = ok (r, t', b')) : WideCacheOK W G R (some t') := by
  unfold nbe.wide.WideReads.step at run
  obtain ⟨⟨checked, _⟩, _, run⟩ := bind_eq_ok run
  cases checked with
  | Err => cases Result.ok_injective run; exact h
  | Ok =>
    obtain ⟨⟨_, _⟩, paid, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact h.debit paid

theorem get (h : WideCacheOK W G R (some t))
    (run : nbe.wide.WideReads.get t e = ok (some mask)) : WordCovers W e mask.val := by
  unfold nbe.wide.WideReads.get at run
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  exact WordsOK.get (P := fun k v => ∀ x : U32, k.val = x.val → WordCovers W x v.val)
    (h t rfl).1 run e (from_u64_u32_val e)

theorem frame (h : WideCacheOK W G R (some t))
    (run : nbe.wide.WideReads.frame t parent hash = ok (some f)) : WideFrameEntry G R f := by
  unfold nbe.wide.WideReads.frame at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨value, read, run⟩ := bind_eq_ok run
  cases value with
  | none => cases Result.ok_injective run
  | some value =>
    obtain ⟨id, eq, entry⟩ := WordsOK.get
      (P := fun _ v => ∃ id : nbe.EnvId, v.val = id.val ∧ WideFrameEntry G R id) (h t rfl).2 read
    have cast : UScalar.cast .U32 value = id := by
      apply UScalar.eq_of_val_eq
      change (value.bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth]
      change value.val % 2 ^ 32 = _
      rw [eq, Nat.mod_eq_of_lt (show id.val < 2 ^ 32 from id.hBounds)]
    unfold core.option.Option.map at run
    obtain ⟨_, mapped, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    change nbe.wide.WideReads.frame.closure.Insts.CoreOpsFunctionFnOnceTupleU64EnvId.call_once
      () value = ok f at mapped
    unfold nbe.wide.WideReads.frame.closure.Insts.CoreOpsFunctionFnOnceTupleU64EnvId.call_once at mapped
    obtain ⟨_, narrow, mapped⟩ := bind_eq_ok mapped
    cases Result.ok_injective mapped
    cases Result.ok_injective narrow
    rw [cast]
    exact entry

theorem insert (h : WideCacheOK W G R (some t)) (covered : WordCovers W e mask.val)
    (run : nbe.wide.WideReads.insert t e mask u b = ok (r, t', u', b')) :
    WideCacheOK W G R (some t') := by
  unfold nbe.wide.WideReads.insert at run
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  obtain ⟨⟨_, _, _, _, _, _⟩, write, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  intro _ eqTable; cases Option.some.inj eqTable
  refine ⟨WordsOK.store (P := fun k v => ∀ x : U32, k.val = x.val → WordCovers W x v.val)
    (h t rfl).1 ?_ write, (h t rfl).2⟩
  intro x eq
  rw [from_u64_u32_val] at eq
  exact UScalar.eq_of_val_eq eq ▸ covered

theorem remember (h : WideCacheOK W G R (some t)) (entry : WideFrameEntry G R f)
    (run : nbe.wide.WideReads.remember_frame t parent hash f u b = ok (r, t', u', b')) :
    WideCacheOK W G R (some t') := by
  unfold nbe.wide.WideReads.remember_frame at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  obtain ⟨⟨_, _, _, _, _, _⟩, write, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  intro _ eqTable; cases Option.some.inj eqTable
  exact ⟨(h t rfl).1, WordsOK.store
    (P := fun _ v => ∃ id : nbe.EnvId, v.val = id.val ∧ WideFrameEntry G R id)
    (h t rfl).2 ⟨f, from_u64_u32_val f, entry⟩ write⟩

end WideCacheOK

end Layered.Nbe.Physical
