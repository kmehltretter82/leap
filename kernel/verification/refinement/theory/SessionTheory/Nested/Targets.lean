module

public import SessionTheory.Nested.Positions

/-!
# Recursive targets in a family of nested copies
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {reg : List (Entry Hd Pl)}
    {us : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)}

section Miss
variable {test : OccurrenceTest Hd} {primary : List Hd} {privAt : Nat → Hd}
    {np cb : Nat} {lsB : List RawUniv} {σ τ : State Hd Pl} {e out : Tree Hd}

/-- Extending an application leaves an already complete parameter prefix unchanged. -/
theorem Hit.append {hd args ci} (h : Hit test cat primary privAt reg e hd ls args ci)
    (a : Tree Hd) : Hit test cat primary privAt reg (.app e a) hd ls (args ++ [a]) ci := by
  obtain ⟨sp, lookup, arity, enough, found⟩ := h
  refine ⟨by simp [Tree.spine, sp], lookup, arity, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length enough]
  exact found

/-- A structural descent cannot replace the head of the same application at
a shorter prefix. The function is visited before the argument, at the same state. -/
theorem Body.spine_of_miss {head : Tree Hd}
    (run : Body test cat primary privAt np lsB cb e σ out τ)
    (miss : ¬ ∃ hd ls args ci, Hit test cat primary privAt σ.1 e hd ls args ci)
    (atom : (∃ h us, head = .const h us) ∨ ∃ i, head = .bound i)
    (sp : e.spine.1 = head) : out.spine.1 = head := by
  induction run with
  | hit h _ _ => exact False.elim (miss ⟨_, _, _, _, h⟩)
  | leaf => exact sp
  | app _ _ _ ih _ =>
    apply ih _ sp
    rintro ⟨hd, us, args, ci, hit⟩
    exact miss ⟨hd, us, _, ci, hit.append _⟩
  | pi | lam | letE | proj | mdata =>
    rcases atom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases sp

end Miss

/-- Read a sibling by its sort in the complete segment, even when another
sibling triggered allocation of the group. -/
theorem Siblings.segment {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    (s : Fin ci.siblingOccs.length) :
    ∃ i : Fin reg.length, i.val = pre.length + s.val ∧
      reg[i].key = ⟨ci.siblingOccs[s], s.val, ls, ds⟩ := by
  obtain ⟨ho, _, hl, h⟩ := hs
  have lt : s.val < es.length := by rw [hl, ← ho]; exact s.isLt
  have hlt : pre.length + s.val < (pre ++ es).length := by simp [lt]
  subst reg
  refine ⟨⟨_, by rw [List.length_append]; exact Nat.lt_add_right _ hlt⟩, rfl, ?_⟩
  change ((pre ++ es ++ post)[pre.length + s.val]'(by rw [List.length_append]; omega)).key = _
  simp only [List.getElem_append_left hlt, List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]
  exact (h (s.cast ho)).1

/-- The selected sibling is at the group's own offset. The full parameters
participate even when two groups have the same erased parameter vector. -/
theorem Valid.sibling_position (v : Valid cat reg)
    {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    (s : Fin ci.siblingOccs.length) {i : Fin reg.length}
    (hi : reg[i].key = ⟨ci.siblingOccs[s], s.val, ls, ds⟩) :
    i.val = pre.length + s.val := by
  obtain ⟨j, hj, hk⟩ := hs.segment he s
  exact (v.position (hi := i.isLt) (hj := j.isLt) (hi.trans hk.symm)).trans hj

/-! ### Reconstructing the full parameter prefix at a copied occurrence -/

namespace Tree

/-- Reinsert the constructor binders skipped by parameter abstraction. -/
theorem lift_abstractParam {e q : Tree Hd} {np cb d : Nat}
    (h : e.abstractParam np cb d = some q) : q.lift cb d = e := by
  induction e generalizing d q <;>
    simp only [abstractParam, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq] at h
  case bound i =>
    split_ifs at h
    all_goals
      cases h
      simp only [lift, bound.injEq]
      split <;> omega
  case app hf ha =>
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    exact congrArg₂ app (hf h₁) (ha h₂)
  case lam n bi t b ht hb =>
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    exact congrArg₂ (lam n bi) (ht h₁) (hb h₂)
  case pi n bi t b ht hb =>
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    exact congrArg₂ (pi n bi) (ht h₁) (hb h₂)
  case letE ht hv hb =>
    obtain ⟨_, h₁, _, h₂, _, h₃, rfl⟩ := h
    simp only [lift, ht h₁, hv h₂, hb h₃]
  case proj hs =>
    obtain ⟨_, h₁, rfl⟩ := h
    simp only [lift, hs h₁]
  case mdata hs =>
    obtain ⟨_, h₁, rfl⟩ := h
    simp only [lift, hs h₁]
  all_goals cases h; rfl

theorem copyLevels_lift (e : Tree Hd) (ps : List Lean.Name) (ls : List RawUniv) (cb d : Nat) :
    (e.lift cb d).copyLevels ps ls = (e.copyLevels ps ls).map (lift cb d) := by
  induction e generalizing d <;>
    simp only [lift, copyLevels, Option.map_some, bind, *, Option.map_bind, Option.bind_map,
      Option.map_map, Function.comp_def]

private theorem lift_twice (e : Tree Hd) (a b k : Nat) :
    (e.lift a k).lift b (a + k) = e.lift (a + b) k := by
  induction e generalizing k <;> simp only [lift, Nat.add_assoc, *]
  split_ifs <;> simp only [bound.injEq] <;> omega

theorem instTerms_lift (e : Tree Hd) (ds : List (Tree Hd)) (cb d : Nat) :
    (e.lift cb d).instTerms ds (d + cb) = (e.instTerms ds d).lift cb d := by
  induction e generalizing d <;>
    simp only [lift, instTerms, show ∀ d : Nat, d + cb + 1 = d + 1 + cb from fun d => by omega, *]
  case bound i =>
    by_cases h : i < d
    · simp [h, show i < d + cb by omega, lift]
    · simp only [h, ↓reduceIte, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      by_cases hi : i < d + ds.length
      · simp only [show i + cb < d + cb + ds.length by omega, hi, ↓reduceDIte]
        simpa using (lift_twice (ds[ds.length - 1 - (i - d)]'(by omega)) d cb 0).symm
      · simp [show ¬i + cb < d + cb + ds.length by omega, hi, lift, h]

private def lower (amount cutoff : Nat) : Tree Hd → Tree Hd
  | .bound i => .bound (if i < cutoff then i else i - amount)
  | .sort u => .sort u
  | .const hd us => .const hd us
  | .app f a => .app (lower amount cutoff f) (lower amount cutoff a)
  | .lam label info t b => .lam label info (lower amount cutoff t) (lower amount (cutoff + 1) b)
  | .pi label info t b => .pi label info (lower amount cutoff t) (lower amount (cutoff + 1) b)
  | .letE label info t v b => .letE label info (lower amount cutoff t) (lower amount cutoff v) (lower amount (cutoff + 1) b)
  | .proj o i s => .proj o i (lower amount cutoff s)
  | .mdata md e => .mdata md (lower amount cutoff e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

private theorem lower_lift (e : Tree Hd) (cb d : Nat) :
    (e.lift cb d).lower cb d = e := by
  induction e generalizing d <;> simp only [lift, lower, *]
  split_ifs <;> simp only [bound.injEq] <;> omega

theorem lift_inj {x y : Tree Hd} {cb d : Nat} (h : x.lift cb d = y.lift cb d) : x = y := by
  simpa only [lower_lift] using congrArg (lower cb d) h

/-- At a second hit in the copied constructor, abstraction recovers the specialization
of the original full parameter. The constructor binders cancel by injectivity of lifting. -/
theorem keyParam_specialize {arg q copied out : Tree Hd} {np np' cb : Nat}
    {ps : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)}
    (clean : ds.map stripMetadata = ds)
    (source : arg.keyParam np cb = some q)
    (copy : arg.copyLevels ps ls = some copied)
    (hit : (copied.instTerms ds cb).keyParam np' cb = some out) :
    ∃ qc, q.copyLevels ps ls = some qc ∧ out = qc.instTerms ds 0 := by
  have hc := congrArg (Option.map stripMetadata) copy
  rw [stripMetadata_copyLevels, ← lift_abstractParam source, copyLevels_lift] at hc
  obtain ⟨qc, hqc, eq⟩ := Option.map_eq_some_iff.mp hc
  refine ⟨qc, hqc, lift_inj (cb := cb) (d := 0) ?_⟩
  rw [lift_abstractParam hit, stripMetadata_instTerms, clean, ← eq]
  simpa only [Nat.zero_add] using instTerms_lift qc ds cb 0

end Tree

theorem clean_keyParams {args ds : List (Tree Hd)} {np cb : Nat}
    (h : args.mapM (Tree.keyParam np cb) = some ds) :
    ds.map Tree.stripMetadata = ds := by
  induction args generalizing ds with
  | nil => simp at h; subst ds; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, rest, hr, rfl⟩ := h
    have hh := congrArg (Option.map Tree.stripMetadata) hd
    rw [Tree.keyParam, Tree.stripMetadata_abstractParam, Tree.stripMetadata_idem,
      ← Tree.keyParam, hd] at hh
    exact congrArg₂ List.cons (Option.some.inj hh).symm (ih hr)

theorem specialize_params {args qs copied out : List (Tree Hd)} {np np' cb : Nat}
    {ps : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)}
    (clean : ds.map Tree.stripMetadata = ds)
    (source : args.mapM (Tree.keyParam np cb) = some qs)
    (copy : args.mapM (Tree.copyLevels ps ls) = some copied)
    (hit : (copied.map (Tree.instTerms ds cb)).mapM (Tree.keyParam np' cb) = some out) :
    ∃ cs, qs.mapM (Tree.copyLevels ps ls) = some cs ∧ out = cs.map (Tree.instTerms ds 0) := by
  induction args generalizing qs copied out with
  | nil =>
    simp at source copy
    subst qs copied
    simp at hit
    exact ⟨List.nil, rfl, hit⟩
  | cons arg args ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at source copy
    obtain ⟨q, hq, qs, hs, rfl⟩ := source
    obtain ⟨x, hx, xs, hc, rfl⟩ := copy
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hit
    obtain ⟨y, hy, ys, hr, rfl⟩ := hit
    obtain ⟨qc, hqc, rfl⟩ := Tree.keyParam_specialize clean hq hx hy
    obtain ⟨cs, hcs, rfl⟩ := ih hs hc hr
    exact ⟨qc :: cs, by simp [hqc, hcs], rfl⟩

/-- Two hits in corresponding constructor prefixes select the specialized full key.
The parameter count and depth concern the prefixes only. No index comparison is required. -/
theorem Key.specialize_hit {args copied : List (Tree Hd)} {np np' cb : Nat}
    {ps : List Lean.Name} {src template dst : Key Hd Pl}
    (clean : src.params.map Tree.stripMetadata = src.params)
    (occ : dst.occ = template.occ) (sort : dst.sort = template.sort)
    (levels : template.levels.mapM (fun u => (univCopy ps src.levels u).map Prod.fst) =
      some dst.levels)
    (source : args.mapM (Tree.keyParam np cb) = some template.params)
    (copy : args.mapM (Tree.copyLevels ps src.levels) = some copied)
    (hit : (copied.map (Tree.instTerms src.params cb)).mapM (Tree.keyParam np' cb) =
      some dst.params) :
    template.specialize ps src.levels src.params = some dst := by
  obtain ⟨cs, hc, eq⟩ := specialize_params clean source copy hit
  simp only [specialize, levels, hc, bind, Option.bind_some, pure, ← occ, ← sort, ← eq]

section CleanRegistry

variable {test : OccurrenceTest Hd} {cat : Catalogue Hd Pl} {primary : List Hd}
    {privAt : Nat → Hd} {np : Nat} {lsB : List RawUniv}

private def CleanParams (reg : List (Entry Hd Pl)) : Prop :=
  ∀ e ∈ reg, e.key.params.map Tree.stripMetadata = e.key.params

private theorem Body.cleanParams {cb e σ out τ}
    (h : Body test cat primary privAt np lsB cb e σ out τ) (p : CleanParams σ.1) :
    CleanParams τ.1 := by
  induction h with
  | hit _ ha hs =>
    cases hs with
    | existing => exact p
    | @allocate es _ siblings _ =>
      intro e he
      rcases List.mem_append.mp he with old | new
      · exact p e old
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem new
      obtain ⟨_, _, eq⟩ := siblings.keyAt hj
      rw [eq]
      exact clean_keyParams ha
  | app _ _ _ l r | lam _ _ l r | pi _ _ l r => exact r (l p)
  | letE _ _ _ t v b => exact b (v (t p))
  | proj _ ih | mdata _ ih => exact ih p
  | leaf => exact p

private theorem Ctors.cleanParams {cs σ outs τ}
    (h : Ctors test cat primary privAt np lsB cs σ outs τ) (p : CleanParams σ.1) :
    CleanParams τ.1 := by
  induction h with
  | nil => exact p
  | cons hb _ ih => exact ih (hb.cleanParams p)

private theorem Queue.cleanParams {reg q outs reg'}
    (h : Queue test cat primary privAt np lsB reg q outs reg') (p : CleanParams reg) :
    CleanParams reg' := by
  induction h with
  | done => exact p
  | step hc _ ih => exact ih (hc.cleanParams p)

/-- Every installed key uses stripped parameters, including siblings allocated by another hit. -/
theorem KeyedDiscovery.cleanParams {inputsAt} {w : DiscoveryAt SessionHead Pl} {levels keys}
    (h : KeyedDiscovery inputsAt w np levels keys) (a : Fin w.registry.length) :
    (keys a).params.map Tree.stripMetadata = (keys a).params := by
  obtain ⟨_, _, _, _, _, run, hk⟩ := h
  obtain ⟨ha, he⟩ := hk a
  rw [he]
  exact run.run.cleanParams (by simp [CleanParams]) _ (List.getElem_mem ha)

end CleanRegistry

/-- Instantiating a uniform sibling application lifts the current group's full parameters. -/
theorem sibling_prefix {ds : List (Tree Hd)} {np cb : Nat} (hlen : ds.length = np) :
    (List.ofFn fun q : Fin np => Tree.bound (cb + (np - 1 - q.val))).map (Tree.instTerms ds cb) =
      ds.map (Tree.lift cb 0) := by
  subst np
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.length_map] at hj'
  have hl : cb + (ds.length - 1 - j) < cb + ds.length := by omega
  have he : ds.length - 1 - (cb + (ds.length - 1 - j) - cb) = j := by omega
  simp only [List.getElem_map, List.getElem_ofFn, Tree.instTerms, Nat.not_lt.mpr (Nat.le_add_right ..),
    hl, ↓reduceDIte, he]

/-- A second successful abstraction at the same depth recovers the original labelled vector. -/
theorem sibling_params {ds out : List (Tree Hd)} {np cb : Nat}
    (clean : ds.map Tree.stripMetadata = ds)
    (hit : (ds.map (Tree.lift cb 0)).mapM (Tree.keyParam np cb) = some out) :
    out = ds := by
  induction ds generalizing out with
  | nil => simpa using hit
  | cons d ds ih =>
    simp only [List.map_cons, List.cons.injEq] at clean
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hit
    obtain ⟨q, hq, qs, hr, rfl⟩ := hit
    have eq := Tree.lift_abstractParam hq
    rw [Tree.stripMetadata_lift, clean.1] at eq
    exact congrArg₂ List.cons (Tree.lift_inj eq) (ih clean.2 hr)

section SelectedTargets

variable {m n : Nat} {keys : Fin n → Key Hd Pl} {templates : Fin m → Key Hd Pl}
    {src : Key Hd Pl} {np np' cb : Nat} {σ τ σ' τ' : State Hd Pl} {i j : Nat}
    {ci ci' : Container Hd Pl} {ls' : List RawUniv} {qs out : List (Tree Hd)}

/-- Read both hit positions in their completed tables. The parameter prefix
is copied at the occurrence depth, before either output is projected. -/
theorem Select.specialized_position
    (installed : Select ls ci qs σ i τ) (selected : Select ls' ci' out σ' j τ')
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (self' : ci'.siblingOccs[ci'.sortIdx]? = some ci'.occ)
    (old : KeysAt templates τ.1) (current : KeysAt keys τ'.1)
    (clean : src.params.map Tree.stripMetadata = src.params)
    (occ : ci'.occ = ci.occ) (sort : ci'.sortIdx = ci.sortIdx)
    (levels : ls.mapM (fun u => (univCopy us src.levels u).map Prod.fst) = some ls')
    {args copied : List (Tree Hd)}
    (source : args.mapM (Tree.keyParam np cb) = some qs)
    (copy : args.mapM (Tree.copyLevels us src.levels) = some copied)
    (hit : (copied.map (Tree.instTerms src.params cb)).mapM (Tree.keyParam np' cb) = some out) :
    ∃ (hi : i < m) (hj : j < n),
      (templates ⟨i, hi⟩).specialize us src.levels src.params = some (keys ⟨j, hj⟩) := by
  obtain ⟨hi, ht⟩ := installed.finalKey self old
  obtain ⟨hj, hk⟩ := selected.finalKey self' current
  refine ⟨hi, hj, ?_⟩
  rw [ht, hk]
  exact Key.specialize_hit clean occ sort levels source copy hit

/-- A direct recursive occurrence has the uniform parameter prefix. Its
selected entry retains the full parameter trees of the source group. -/
theorem Select.sibling_position
    (selected : Select src.levels ci out σ i τ)
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (current : KeysAt keys τ.1)
    (clean : src.params.map Tree.stripMetadata = src.params)
    (len : src.params.length = np)
    (hit : ((List.ofFn fun q : Fin np => Tree.bound (cb + (np - 1 - q.val))).map
      (Tree.instTerms src.params cb)).mapM (Tree.keyParam np' cb) = some out) :
    ∃ hi : i < n, keys ⟨i, hi⟩ = ⟨ci.occ, ci.sortIdx, src.levels, src.params⟩ := by
  rw [sibling_prefix len] at hit
  obtain rfl := sibling_params clean hit
  exact selected.finalKey self current

end SelectedTargets

private theorem mapM_copy_append {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x y} (hx : f x = some y) :
    (xs ++ [x]).mapM f = some (ys ++ [y]) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp [hx]
  | cons a xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hb, ih hbs]

/-- Copying levels and instantiating the parameters of a constant application
preserve its head and the order of its complete annotated argument vector. -/
theorem Tree.specialized_spine {ls' : List RawUniv} {e ec : Tree Hd} {hd : Hd} {args : List (Tree Hd)}
    (sp : e.spine = (.const hd ls, args)) (copy : e.copyLevels us ls' = some ec)
    (params : List (Tree Hd)) (depth : Nat) :
    ∃ levels copied,
      ls.mapM (fun u => (univCopy us ls' u).map Prod.fst) = some levels ∧
      args.mapM (Tree.copyLevels us ls') = some copied ∧
      (ec.instTerms params depth).spine =
        (.const hd levels, copied.map (Tree.instTerms params depth)) := by
  induction e generalizing args ec <;>
    simp only [spine, Prod.mk.injEq, reduceCtorEq, false_and] at sp
  case const =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := sp
    simp only [copyLevels, Option.map_eq_some_iff] at copy
    obtain ⟨levels, h, rfl⟩ := copy
    exact ⟨levels, List.nil, h, rfl, rfl⟩
  case app f a ih _ =>
    simp only [copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at copy
    obtain ⟨fc, hf, ac, ha, rfl⟩ := copy
    obtain ⟨levels, copied, hl, hargs, hsp⟩ := ih (Prod.ext sp.1 rfl) hf
    refine ⟨levels, copied ++ [ac], hl, ?_, ?_⟩
    · rw [← sp.2]
      exact mapM_copy_append hargs ha
    · simp [instTerms, spine, hsp]

/-- A new constant head after specialization either preserves the original
constant or comes from an instantiated parameter. A bound head under the
current binders cannot supply a new constant. -/
theorem Tree.specialized_head {e ec : Tree Hd} {hd : Hd} {levels : List RawUniv}
    {params : List (Tree Hd)} {cb : Nat}
    (copy : e.copyLevels us ls = some ec)
    (head : (ec.instTerms params cb).spine.1 = .const hd levels) :
    (∃ old, e.spine.1 = .const hd old) ∨
    (∃ i, e.spine.1 = .bound i ∧ cb ≤ i ∧ i - cb < params.length) := by
  induction e generalizing ec with
  | app f a ih _ =>
    simp only [copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at copy
    obtain ⟨fc, hf, ac, _, rfl⟩ := copy
    exact ih hf head
  | bound i =>
    simp only [copyLevels, Option.some.injEq] at copy
    subst ec
    simp only [instTerms] at head
    split at head
    · cases head
    split at head
    · exact .inr ⟨i, rfl, by omega, by omega⟩
    · cases head
  | const h old =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp copy
    cases head
    exact .inl ⟨old, rfl⟩
  | lam | pi =>
    simp only [copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at copy
    obtain ⟨_, _, _, _, rfl⟩ := copy
    cases head
  | letE =>
    simp only [copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at copy
    obtain ⟨_, _, _, _, _, _, rfl⟩ := copy
    cases head
  | proj | mdata | sort =>
    simp only [copyLevels, Option.map_eq_some_iff] at copy
    obtain ⟨_, _, rfl⟩ := copy
    cases head
  | natLit | strLit | byteArrayLit =>
    cases copy
    cases head

private theorem mapM_copy_take {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (n : Nat) : (xs.take n).mapM f = some (ys.take n) := by
  induction xs generalizing n ys with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases n with
    | zero => rfl
    | succ n => simp [hy, ih hys n]

/-- For the same catalogue slot, the two complete applications determine
the copied prefix and hence the selected position, independently of indices. -/
theorem Select.specialized_application {m n : Nat} {keys : Fin n → Key Hd Pl}
    {templates : Fin m → Key Hd Pl} {src : Key Hd Pl} {np np' cb : Nat}
    {σ τ σ' τ' : State Hd Pl} {i j : Nat} {ci ci' : Container Hd Pl}
    {ls' : List RawUniv} {qs out args args' : List (Tree Hd)} {e ec : Tree Hd} {hd hd' : Hd}
    (installed : Select ls ci qs σ i τ) (selected : Select ls' ci' out σ' j τ')
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (self' : ci'.siblingOccs[ci'.sortIdx]? = some ci'.occ)
    (old : KeysAt templates τ.1) (current : KeysAt keys τ'.1)
    (clean : src.params.map Tree.stripMetadata = src.params)
    (occ : ci'.occ = ci.occ) (sort : ci'.sortIdx = ci.sortIdx) (arity : ci'.nparams = ci.nparams)
    (sp : e.spine = (.const hd ls, args))
    (copy : e.copyLevels us src.levels = some ec)
    (sp' : (ec.instTerms src.params cb).spine = (.const hd' ls', args'))
    (source : (args.take ci.nparams).mapM (Tree.keyParam np cb) = some qs)
    (hit : (args'.take ci'.nparams).mapM (Tree.keyParam np' cb) = some out) :
    ∃ (hi : i < m) (hj : j < n),
      (templates ⟨i, hi⟩).specialize us src.levels src.params = some (keys ⟨j, hj⟩) := by
  obtain ⟨levels, copied, hl, hargs, hsp⟩ := Tree.specialized_spine sp copy src.params cb
  rw [hsp] at sp'
  cases sp'
  rw [arity, ← List.map_take] at hit
  exact installed.specialized_position selected self self' old current clean occ sort hl
    source (mapM_copy_take hargs ci.nparams) hit

private theorem copy_bounds (ps : List Lean.Name) (levels : List RawUniv) (xs : List Nat) :
    (xs.map (Tree.bound (Hd := Hd))).mapM (Tree.copyLevels ps levels) =
      some (xs.map Tree.bound) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Tree.copyLevels, ih]

/-- At a primary sibling the original parameter arguments are bound variables.
The specialized application therefore reads exactly the lifted source parameters. -/
theorem Select.sibling_application {n : Nat} {keys : Fin n → Key Hd Pl}
    {src : Key Hd Pl} {np np' cb : Nat} {σ τ : State Hd Pl} {i : Nat}
    {ci : Container Hd Pl} {out args args' : List (Tree Hd)} {e ec : Tree Hd} {hd hd' : Hd}
    (selected : Select src.levels ci out σ i τ)
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ) (current : KeysAt keys τ.1)
    (clean : src.params.map Tree.stripMetadata = src.params)
    (len : src.params.length = np) (arity : ci.nparams = np)
    (sp : e.spine = (.const hd ls, args))
    (copy : e.copyLevels us src.levels = some ec)
    (sp' : (ec.instTerms src.params cb).spine = (.const hd' src.levels, args'))
    (uniform : args.take np = List.ofFn fun q : Fin np => Tree.bound (cb + (np - 1 - q.val)))
    (hit : (args'.take ci.nparams).mapM (Tree.keyParam np' cb) = some out) :
    ∃ hi : i < n, keys ⟨i, hi⟩ = ⟨ci.occ, ci.sortIdx, src.levels, src.params⟩ := by
  obtain ⟨levels, copied, _, hargs, hsp⟩ := Tree.specialized_spine sp copy src.params cb
  rw [hsp] at sp'
  cases sp'
  have ht := mapM_copy_take hargs np
  let bs := List.ofFn fun q : Fin np => cb + (np - 1 - q.val)
  have he : args.take np = bs.map Tree.bound := by rw [uniform]; simp [bs, Function.comp_def]
  rw [he, copy_bounds] at ht
  rw [arity, ← List.map_take, ← Option.some.inj ht, ← he, uniform] at hit
  exact selected.sibling_position self current clean len hit

private theorem Tree.stripped_bound {e : Tree Hd} {i : Nat} (h : e.erase = .bound i) :
    e.stripMetadata = .bound i := by
  induction e <;> simp only [erase, stripMetadata, reduceCtorEq, Tree.bound.injEq, DExpr.bound.injEq] at *
  all_goals solve | assumption | exact ‹_ → _› h

/-- Only bound-variable prefixes can be recovered from erasure here. This
does not reconstruct the annotated arguments of a container application. -/
theorem Tree.uniform_prefix {e : Tree Hd} {hd : Hd} {args : List (Tree Hd)} {np cb : Nat}
    (clean : e.stripMetadata = e) (sp : e.spine = (.const hd ls, args))
    (prefixEq : e.erase.spine.2.take np =
      List.ofFn fun q : Fin np => DExpr.bound (cb + (np - 1 - q.val))) :
    args.take np = List.ofFn fun q : Fin np => Tree.bound (cb + (np - 1 - q.val)) := by
  have cleanArgs : ∀ a ∈ args, a.stripMetadata = a := by
    have go : ∀ t : Tree Hd, t.stripMetadata = t → ∀ a ∈ t.spine.2, a.stripMetadata = a := by
      intro t
      induction t with
      | app f a ih _ =>
        simp only [stripMetadata, Tree.app.injEq, spine, List.mem_append, List.mem_singleton]
        rintro ⟨hf, ha⟩ x (hx | rfl)
        · exact ih hf x hx
        · exact ha
      | _ => intro _ _ hm; cases hm
    simpa only [sp] using go e clean
  rw [(spine_const sp).1] at prefixEq
  change (args.map erase).take np = _ at prefixEq
  rw [← List.map_take] at prefixEq
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_ofFn] using congrArg List.length prefixEq
  intro i hi hj
  have h := congrArg (fun xs => xs[i]?) prefixEq
  simp only [List.getElem?_eq_getElem (by simpa only [List.length_map] using hi :
    i < ((args.take np).map erase).length), List.getElem_map,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj :
    i < (List.ofFn fun q : Fin np => DExpr.bound (Hd := Hd) (cb + (np - 1 - q.val))).length),
    List.getElem_ofFn, Option.some.injEq] at h
  rw [← cleanArgs _ (List.mem_of_mem_take (List.getElem_mem hi)), List.getElem_ofFn]
  exact stripped_bound h

private theorem mapM_finish {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (g : β → γ) (h : xs.mapM f = some ys) :
    xs.mapM (fun x => (f x).map g) = some (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    simp [hy, ih hys]

/-- The two lists consumed by the semantic recursive-field check, in its
copy-then-instantiate order. -/
theorem Key.specialize_project {t out : Key Hd Pl}
    (h : t.specialize us ls ds = some out) :
    out.erase.containerOcc = t.erase.containerOcc ∧
    out.erase.containerSort = t.erase.containerSort ∧
    (∃ levels, t.erase.rawLevels.mapM (fun u => (univCopy us ls u).map Prod.fst) = some levels ∧
      out.erase.rawLevels = levels) ∧
    (∃ params, t.erase.abstractedParams.mapM (fun q =>
      (DExpr.copyLevels us ls q).map (DExpr.instTerms (ds.map Tree.erase) 0)) = some params ∧
      out.erase.abstractedParams = params) := by
  obtain ⟨levels, params, hl, hp, ho⟩ := Key.specialize_erase h
  rw [ho]
  exact ⟨rfl, rfl, ⟨_, hl, rfl⟩, ⟨_, mapM_finish _ hp, rfl⟩⟩

/-- Project the source, template and result of a successful specialization together.
The result position is fixed before forgetting the annotations. -/
theorem Key.specialize_project_at {src t out : Key Hd Pl}
    {a b c : AuxKeyAt Hd Pl} (hs : src.erase = a) (ht : t.erase = b) (ho : out.erase = c)
    (h : t.specialize us src.levels src.params = some out) :
    c.containerOcc = b.containerOcc ∧ c.containerSort = b.containerSort ∧
    (∃ levels, b.rawLevels.mapM (fun u => (univCopy us a.rawLevels u).map Prod.fst) = some levels ∧
      c.rawLevels = levels) ∧
    (∃ params, b.abstractedParams.mapM (fun q =>
      (DExpr.copyLevels us a.rawLevels q).map (DExpr.instTerms a.abstractedParams 0)) = some params ∧
      c.abstractedParams = params) := by
  subst a b c
  exact Key.specialize_project h

variable {p n : Nat}

/-- The installing target is a sort in the original block. Read a private
template by that ordinal before specializing it to the current group. -/
def targetKey (occ : Fin p → Pl) (template : Fin n → Key Hd Pl)
    (names : List Lean.Name) (levels : List RawUniv) (params : List (Tree Hd)) :
    Fin p ⊕ Fin n → Option (Key Hd Pl)
  | .inl s => some ⟨occ s, s.val, levels, params⟩
  | .inr a => (template a).specialize names levels params

/-- Combine the contiguous sibling segment with the family image of the
installing templates. Different templates may specialize to the same entry. -/
theorem Siblings.family {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    {template : Fin n → Key Hd Pl} {famAux : Fin n → Fin reg.length}
    (ha : ∀ a, (template a).specialize us ls ds = some reg[famAux a].key) :
    ∃ fam : Fin ci.siblingOccs.length ⊕ Fin n → Fin reg.length,
      (∀ s, (fam (.inl s)).val = pre.length + s.val) ∧
      (∀ a, fam (.inr a) = famAux a) ∧
      ∀ t, targetKey (fun s => ci.siblingOccs[s]) template us ls ds t = some reg[fam t].key := by
  choose sib hp hk using hs.segment he
  refine ⟨Sum.elim sib famAux, hp, fun _ => rfl, ?_⟩
  rintro (s | a)
  · exact congrArg some (hk s).symm
  · exact ha a

/-- The actual field and the family map select the same ordinal. Equality of
the source data is required before erasure. -/
theorem Valid.target_position (v : Valid cat reg)
    {occ : Fin p → Pl} {template : Fin n → Key Hd Pl}
    {fam : Fin p ⊕ Fin n → Fin reg.length}
    (hf : ∀ t, targetKey occ template us ls ds t = some reg[fam t].key)
    {src dst : Fin reg.length}
    (hl : reg[src].key.levels = ls) (hp : reg[src].key.params = ds)
    {t : Fin p ⊕ Fin n}
    (ht : targetKey occ template us reg[src].key.levels reg[src].key.params t =
      some reg[dst].key) : dst = fam t := by
  rw [hl, hp] at ht
  exact Fin.ext (v.position (hi := dst.isLt) (hj := (fam t).isLt)
    (Option.some.inj (ht.symm.trans (hf t))))

end Leap.SessionTheory.Nested
