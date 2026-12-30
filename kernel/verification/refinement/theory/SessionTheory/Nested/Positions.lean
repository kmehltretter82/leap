module

public import SessionTheory.Nested.Agreement

/-!
# Positions in the final discovery registry
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {reg : List (Entry Hd Pl)}

/-- Append preserves the full entry and its interpretation at the same ordinal. -/
theorem Extends.lookup {σ τ : State Hd Pl} (h : Extends σ τ)
    (i : Nat) (hi : i < σ.1.length) :
    ∃ hj : i < τ.1.length, τ.1[i] = σ.1[i] ∧
      (eraseState τ).1[i]'(by simpa [eraseState] using hj) = σ.1[i].erase := by
  obtain ⟨added, he, _⟩ := h
  refine ⟨by rw [he, List.length_append]; omega, ?_⟩
  simp only [eraseState, List.getElem_map, he, List.getElem_append_left hi, and_self]

private theorem atOffset {pre es post : List (Entry Hd Pl)} (hs : reg = pre ++ es ++ post)
    {j : Nat} (hj : j < es.length) :
    ∃ h : pre.length + j < reg.length, reg[pre.length + j] = es[j] := by
  subst reg
  have lt : pre.length + j < (pre ++ es).length := by simp [hj]
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left lt, List.getElem_append_right (by omega)]
  simp

/-- At each ordinal the entire sibling group projects to the specialization
specified by the source catalogue, with the original within-group index. -/
theorem Valid.origin (v : Valid cat reg) (i : Fin reg.length) :
    ∃ hd ci ls ds es pre post, cat hd = some ci ∧ Siblings ls ci ds es ∧
      reg = pre ++ es ++ post ∧ i.val = pre.length + reg[i].key.sort ∧
      SiblingsAt ls ci.erase (ds.map Tree.erase) (es.map Entry.erase) := by
  obtain ⟨hd, ci, ls, ds, es, pre, post, hc, hs, hm, he⟩ :=
    v.2 reg[i] (List.getElem_mem i.isLt)
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hm
  obtain ⟨hlt, ho⟩ := atOffset he hj
  have hpos : i.val = pre.length + j :=
    v.position (hi := i.isLt) (hj := hlt) (congrArg Entry.key (hj'.symm.trans ho.symm))
  obtain ⟨_, _, hk⟩ := hs.keyAt hj
  refine ⟨hd, ci, ls, ds, es, pre, post, hc, hs, he, ?_, hs.erase⟩
  rw [← hj', hk]
  exact hpos

/-- Two nonempty groups for one ordered sibling vector and the same full inputs
start at the same ordinal. Compare the first siblings, even when a later one triggered allocation. -/
theorem Valid.group_start (v : Valid cat reg)
    {ci ci' : Container Hd Pl} {ls : List RawUniv} {ds : List (Tree Hd)}
    {xs ys a b c d : List (Entry Hd Pl)}
    (hx : Siblings ls ci ds xs) (hy : Siblings ls ci' ds ys)
    (hocc : ci.siblingOccs = ci'.siblingOccs) (hne : 0 < xs.length)
    (ex : reg = a ++ xs ++ b) (ey : reg = c ++ ys ++ d) : a.length = c.length := by
  have hs : 0 < ys.length := by
    obtain ⟨ox, _, lx, _⟩ := hx
    obtain ⟨oy, _, ly, _⟩ := hy
    rw [ly, ← oy, ← hocc, ox, ← lx]
    exact hne
  obtain ⟨ox, ho, hk⟩ := hx.keyAt hne
  obtain ⟨oy, ho', hk'⟩ := hy.keyAt hs
  rw [hocc] at ho
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨hi, ha⟩ := atOffset ex hne
  obtain ⟨hj, hc⟩ := atOffset ey hs
  simp only [Nat.add_zero] at ha hc
  exact v.position (hi := hi) (hj := hj) (by rw [ha, hc, hk, hk'])

/-- Both consumers specialize the same template, but neither the template-to-member
map nor erasure has to be injective. -/
theorem Valid.specialized_position (v : Valid cat reg)
    {us : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)} {template : Key Hd Pl}
    {i j : Fin reg.length}
    (hi : template.specialize us ls ds = some reg[i].key)
    (hj : template.specialize us ls ds = some reg[j].key) : i = j :=
  Fin.ext (v.position (hi := i.isLt) (hj := j.isLt) (Option.some.inj (hi.symm.trans hj)))

/-- Starting with the primary seeds, discovery determines one ordered registry.
The projected queue has the same output positions, including all auxiliary copies. -/
theorem Queue.discovery {test : OccurrenceTest Hd} {primary : List Hd} {privAt : Nat → Hd} {np : Nat} {lsB : List RawUniv}
    {seeds outs} (h : Queue test cat primary privAt np lsB List.nil seeds outs reg)
    (coh : Coherent cat) (lit : LiteralKind → Hd → Prop)
    (sound : ∀ p d, test p d → d.erase.Mentions p lit) :
    Valid cat reg ∧
    List.Forall₂ (fun xs ys => xs.length = ys.length) (seeds ++ reg.map Entry.bodies) outs ∧
    PositiveQueue (eraseCatalogue cat) primary privAt lit np lsB List.nil
      (seeds.map (List.map Tree.erase)) (outs.map (List.map Tree.erase)) (reg.map Entry.erase) ∧
    ∀ outs' reg', Queue test cat primary privAt np lsB List.nil seeds outs' reg' →
      outs = outs' ∧ reg = reg' := by
  obtain ⟨added, he, ha⟩ := h.align
  simp only [List.nil_append] at he
  refine ⟨h.valid coh .nil, he.symm ▸ ha, h.project lit sound coh, fun _ _ h' => ?_⟩
  exact h.agree h' coh .nil (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

theorem SessionQueue.project {catalogue : Catalogue SessionHead Pl} {heads n levels seeds outs entries}
    (h : SessionQueue catalogue heads n levels List.nil seeds outs entries) (coh : Coherent catalogue) :
    PositiveQueue (eraseCatalogue catalogue) heads SessionHead.priv sessionLitSupport n levels List.nil
      (seeds.map (List.map Tree.erase)) (outs.map (List.map Tree.erase)) (entries.map Entry.erase) :=
  Queue.project sessionLitSupport (fun _ _ h => h) h coh

section Flat

variable {catalogue : Catalogue SessionHead Pl} {heads : List SessionHead} {np : Nat}
    {levels : List RawUniv}

private theorem flat_body {e : Tree SessionHead} {cb σ out τ}
    (h : ReplaceBodyAt (eraseCatalogue catalogue) heads SessionHead.priv sessionLitSupport
      np levels cb e.erase σ out τ) (empty : τ.1.length = 0)
    (q : List (List (Tree SessionHead))) :
    Body sessionOccurs catalogue heads SessionHead.priv np levels cb e ([], q) e ([], q) := by
  induction e generalizing cb σ out τ
  all_goals try exact .leaf trivial
  case mdata ih => exact .mdata (ih h empty)
  all_goals
    simp only [Tree.erase] at h
    cases h
    case existing a _ _ => exact False.elim (Nat.not_lt_zero _ (a.isLt.trans_le empty.le))
    case allocate lt => simp only [List.length_append] at empty; omega
    case leaf h => contradiction
  case app.app ihf iha _ _ _ hf miss ha =>
    refine .app ?_ (ihf hf (Nat.eq_zero_of_le_zero (ha.reg_le.trans_eq empty))) (iha ha empty)
    rintro ⟨hd, ls, args, ci, hit⟩
    have zero := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((hf.reg_le.trans ha.reg_le).trans_eq empty))
    rw [zero] at miss
    exact miss ⟨hd, ls, _, _, hit.erase sessionLitSupport (fun _ _ h => h)⟩
  case lam.lam iht ihb _ _ _ ht hb =>
    exact .lam (iht ht (Nat.eq_zero_of_le_zero (hb.reg_le.trans_eq empty))) (ihb hb empty)
  case pi.pi iht ihb _ _ _ ht hb =>
    exact .pi (iht ht (Nat.eq_zero_of_le_zero (hb.reg_le.trans_eq empty))) (ihb hb empty)
  case letE.letE iht ihv ihb _ _ _ _ _ hv ht hb =>
    have mid := Nat.eq_zero_of_le_zero (hb.reg_le.trans_eq empty)
    exact .letE (iht ht (Nat.eq_zero_of_le_zero (hv.reg_le.trans_eq mid))) (ihv hv mid) (ihb hb empty)
  case proj.proj ih _ hx => exact .proj (ih hx empty)

/-- With no allocation or prior registry, an erased traversal certifies the flat
run on the submitted trees. No choice of binder annotations can introduce a hit. -/
theorem SessionQueue.flat {seeds : List (List (Tree SessionHead))}
    (h : ∀ ss ∈ seeds.map (List.map Tree.erase), ∀ e ∈ ss,
      ReplaceBodyAt (eraseCatalogue catalogue) heads SessionHead.priv sessionLitSupport
        np levels 0 e ([], []) e ([], [])) :
    SessionQueue catalogue heads np levels List.nil seeds seeds List.nil := by
  induction seeds with
  | nil => exact .done
  | cons item rest ih =>
    simp only [List.map_cons, List.forall_mem_cons] at h
    refine .step ?_ (ih h.2)
    have all := h.1
    clear h
    induction item with
    | nil => exact .nil
    | cons c cs ihc =>
      simp only [List.map_cons, List.forall_mem_cons] at all
      exact .cons (flat_body all.1 rfl rest) (ihc all.2)

end Flat

/-- The input language has no metadata wrappers. In particular a container head
cannot be hidden from the spine test by a wrapper erased in the presentation. -/
def MetadataFree (rows : List (List (Tree SessionHead))) : Prop :=
  ∀ row ∈ rows, ∀ e ∈ row, e.stripMetadata = e

private theorem stripped_head {e : Tree Hd} {hd : Hd} {ls : List RawUniv}
    (h : e.erase.spine.1 = .const hd ls) : e.stripMetadata.spine.1 = .const hd ls := by
  induction e <;> simp only [Tree.erase, Tree.stripMetadata, Tree.spine, DExpr.spine,
    reduceCtorEq, Tree.const.injEq, DExpr.const.injEq] at *
  all_goals solve | assumption | exact ‹_ → _› h

/-- On session input an erased container hit forces an annotated hit. In particular,
a structural application step cannot bypass recognition at a metadata-free head. -/
theorem sessionHit_of_erased {catalogue : Catalogue SessionHead Pl} {primary} {reg : List (Entry SessionHead Pl)}
    {e : Tree SessionHead} {hd ls args ci} (clean : e.stripMetadata = e)
    (h : ContainerHit (eraseCatalogue catalogue) primary SessionHead.priv sessionLitSupport
      (reg.map Entry.erase) e.erase hd ls args ci) :
    ∃ xs c, Hit sessionOccurs catalogue primary SessionHead.priv reg e hd ls xs c := by
  obtain ⟨hs, hc, hl, hn, d, hm, ho⟩ := h
  obtain ⟨c, hcat, rfl⟩ := Option.map_eq_some_iff.mp hc
  have head := stripped_head (congrArg Prod.fst hs)
  rw [clean] at head
  have he : e.spine = (.const hd ls, e.spine.2) := Prod.ext head rfl
  have eq := congrArg Prod.snd (hs.symm.trans (Tree.spine_const he).1)
  change args = e.spine.2.map Tree.erase at eq
  subst args
  rw [← List.map_take] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact ⟨_, c, he, hcat, hl, by simpa [Container.erase] using hn,
    x, hx, by simpa only [sessionOccurs, List.length_map] using ho⟩

/-- An annotated run with the given erased presentation. The caller supplies the
connection from the input trees to declarations and constructor handles. -/
structure SessionDiscovery (w : DiscoveryAt SessionHead Pl) (np : Nat) (levels : List RawUniv)
    (catalogue : Catalogue SessionHead Pl) (seeds outs : List (List (Tree SessionHead)))
    (entries : List (Entry SessionHead Pl)) : Prop where
  seedsClean : MetadataFree seeds
  catalogueClean : ∀ hd ci, catalogue hd = some ci → MetadataFree ci.siblingCtors
  coherent : Coherent catalogue
  run : SessionQueue catalogue w.primary np levels List.nil seeds outs entries
  containers : w.containers = eraseCatalogue catalogue
  inputs : w.seeds = seeds.map (List.map Tree.erase)
  outputs : w.outss = outs.map (List.map Tree.erase)
  registry : w.registry = entries.map Entry.erase

theorem SessionDiscovery.project {w : DiscoveryAt SessionHead Pl} {np levels catalogue seeds outs entries}
    (h : SessionDiscovery w np levels catalogue seeds outs entries) :
    Valid catalogue entries ∧
    PositiveQueue w.containers w.primary SessionHead.priv sessionLitSupport np levels List.nil
      w.seeds w.outss w.registry := by
  rw [h.containers, h.inputs, h.outputs, h.registry]
  exact ⟨h.run.valid h.coherent .nil, SessionQueue.project h.run h.coherent⟩

theorem SessionDiscovery.position {w : DiscoveryAt SessionHead Pl} {np levels catalogue seeds outs entries}
    (h : SessionDiscovery w np levels catalogue seeds outs entries)
    (i : Fin entries.length) :
    ∃ hi : i.val < w.registry.length, w.registry[i.val]'hi = entries[i].erase := by
  rw [h.registry]
  exact ⟨by simp, List.getElem_map ..⟩


/-- The input relation pins the catalogue and seeds of the very run supplying the ordered keys. -/
def KeyedDiscovery
    (inputsAt : Catalogue SessionHead Pl → List (List (Tree SessionHead)) → Prop)
    (w : DiscoveryAt SessionHead Pl) (np : Nat) (levels : List RawUniv)
    (keys : Fin w.registry.length → Key SessionHead Pl) : Prop :=
  ∃ catalogue seeds outs entries,
    inputsAt catalogue seeds ∧ SessionDiscovery w np levels catalogue seeds outs entries ∧
    ∀ a : Fin w.registry.length, ∃ ha : a.val < entries.length, keys a = (entries[a.val]'ha).key

theorem KeyedDiscovery.project {inputsAt} {w : DiscoveryAt SessionHead Pl} {np levels keys}
    (h : KeyedDiscovery inputsAt w np levels keys) :
    PositiveQueue w.containers w.primary SessionHead.priv sessionLitSupport np levels List.nil
      w.seeds w.outss w.registry := by
  obtain ⟨_, _, _, _, _, run, _⟩ := h
  exact run.project.2

theorem KeyedDiscovery.keyAt {inputsAt} {w : DiscoveryAt SessionHead Pl} {np levels keys}
    (h : KeyedDiscovery inputsAt w np levels keys) (a : Fin w.registry.length) :
    (keys a).erase = w.registry[a].key := by
  obtain ⟨_, _, _, _, _, run, atKey⟩ := h
  obtain ⟨ha, he⟩ := atKey a
  obtain ⟨_, hp⟩ := run.position ⟨a.val, ha⟩
  rw [he]
  exact (congrArg AuxEntryAt.key hp).symm

theorem KeyedDiscovery.unique {inputsAt} {w : DiscoveryAt SessionHead Pl} {np levels keys}
    (h : KeyedDiscovery inputsAt w np levels keys) {a b : Fin w.registry.length}
    (eq : keys a = keys b) : a = b := by
  obtain ⟨_, _, _, _, _, run, atKey⟩ := h
  obtain ⟨ha, he⟩ := atKey a
  obtain ⟨hb, hf⟩ := atKey b
  exact Fin.ext (run.project.1.position (hi := ha) (hj := hb) (he.symm.trans (eq.trans hf)))

/-- A sibling and the first member of its allocation carry the same annotated parameters. -/
theorem Valid.paramsAtStart (v : Valid cat reg) (i : Fin reg.length) :
    ∃ j : Fin reg.length, j.val + reg[i].key.sort = i.val ∧ reg[j].key.params = reg[i].key.params := by
  obtain ⟨_, _, _, _, es, pre, _, _, hs, hm, he⟩ :=
    v.2 reg[i] (List.getElem_mem i.isLt)
  obtain ⟨s, lt, eq⟩ := List.getElem_of_mem hm
  obtain ⟨hi, slot⟩ := atOffset he lt
  have pos := v.position (hi := hi) (hj := i.isLt) (congrArg Entry.key (slot.trans eq))
  have ne : 0 < es.length := Nat.zero_lt_of_lt lt
  obtain ⟨hj, first⟩ := atOffset he ne
  obtain ⟨_, _, h0⟩ := hs.keyAt ne
  obtain ⟨_, _, h⟩ := hs.keyAt lt
  refine ⟨⟨_, hj⟩, ?_, ?_⟩
  · rw [← eq, h]
    exact pos
  · change reg[pre.length + 0].key.params = _
    rw [first, h0, ← eq, h]

/-- The allocated start is determined by the ordinal and the sibling sort, even when
another allocation has identical erased parameters. -/
theorem KeyedDiscovery.paramsAtStart {inputsAt} {w : DiscoveryAt SessionHead Pl} {np levels keys}
    (h : KeyedDiscovery inputsAt w np levels keys) (a : Fin w.registry.length) :
    ∃ j : Fin w.registry.length, j.val + w.registry[a].key.containerSort = a.val ∧
      (keys j).params = (keys a).params := by
  rw [← h.keyAt a]
  obtain ⟨_, _, _, entries, _, run, atKey⟩ := h
  obtain ⟨ha, he⟩ := atKey a
  obtain ⟨j, pos, params⟩ := run.project.1.paramsAtStart ⟨a.val, ha⟩
  have lt : j.val < w.registry.length := by simp [run.registry]
  obtain ⟨_, hj⟩ := atKey ⟨j.val, lt⟩
  refine ⟨⟨_, lt⟩, ?_, ?_⟩
  · rw [he]; exact pos
  · rw [he, hj]; exact params

/-- Project allocation evidence at an ordinal without inferring it from an erased key. -/
theorem KeyedDiscovery.allocation {inputsAt} {w : DiscoveryAt SessionHead Pl} {n levels keys}
    (h : KeyedDiscovery inputsAt w n levels keys) (a : Fin w.registry.length) :
    ∃ hd ci ls ds es, w.containers hd = some ci ∧ SiblingsAt ls ci ds es ∧
      w.registry[a] ∈ es ∧ ∀ e ∈ es, e ∈ w.registry := by
  obtain ⟨cat, _, _, entries, _, run, _⟩ := h
  obtain ⟨i, hi⟩ : ∃ i : Fin entries.length, w.registry[a] = entries[i].erase := by
    have lt : a.val < entries.length := by simpa [run.registry] using a.isLt
    exact ⟨⟨a.val, lt⟩, (run.position ⟨a.val, lt⟩).choose_spec⟩
  obtain ⟨hd, ci, ls, ds, es, pre, post, hc, hs, hm, he⟩ :=
    run.project.1.2 entries[i] (List.getElem_mem i.isLt)
  refine ⟨hd, ci.erase, ls, ds.map Tree.erase, es.map Entry.erase, ?_, hs.erase, ?_, ?_⟩
  · rw [run.containers]
    simp [eraseCatalogue, hc]
  · rw [hi]
    exact List.mem_map_of_mem hm
  · intro e mem
    rw [run.registry, he, List.map_append, List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ mem)

section Selections

variable {test : OccurrenceTest Hd} {primary : List Hd} {privAt : Nat → Hd}
    {np n : Nat} {lsB : List RawUniv} {keys : Fin n → Key Hd Pl}

/-- The discovery registry at this step is a prefix of the final table of full keys. -/
def KeysAt (keys : Fin n → Key Hd Pl) (es : List (Entry Hd Pl)) : Prop :=
  ∀ i : Fin es.length, ∃ hi : i.val < n, keys ⟨i.val, hi⟩ = es[i].key

theorem KeysAt.before {σ τ : State Hd Pl} (h : KeysAt keys τ.1) (ext : Extends σ τ) :
    KeysAt keys σ.1 := by
  intro i
  obtain ⟨hj, eq, _⟩ := ext.lookup i.val i.isLt
  obtain ⟨hi, hk⟩ := h ⟨i.val, hj⟩
  exact ⟨hi, hk.trans (congrArg Entry.key eq)⟩

/-- At the private head written by a hit, the final key is the full abstracted prefix
of that application. The remaining arguments are the indices of the occurrence. -/
theorem Select.finalKey {ls} {ci : Container Hd Pl} {ds σ i τ}
    (h : Select ls ci ds σ i τ) (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (final : KeysAt keys τ.1) :
    ∃ hi : i < n, keys ⟨i, hi⟩ = ⟨ci.occ, ci.sortIdx, ls, ds⟩ := by
  obtain ⟨hi, eq⟩ := h.position self
  obtain ⟨hj, hk⟩ := final ⟨i, hi⟩
  exact ⟨hj, hk.trans eq⟩

/-- A constructor body and its actual replacement, with each intermediate selection
readable at the same ordinal in the completed table. -/
def BodyAt (test : OccurrenceTest Hd) (cat : Catalogue Hd Pl) (primary : List Hd)
    (privAt : Nat → Hd) (np : Nat) (lsB : List RawUniv) (keys : Fin n → Key Hd Pl)
    (src dst : Tree Hd) : Prop :=
  ∃ σ τ, Body test cat primary privAt np lsB 0 src σ dst τ ∧ KeysAt keys τ.1

theorem Ctors.positions {cs σ outs τ} (h : Ctors test cat primary privAt np lsB cs σ outs τ)
    (final : KeysAt keys τ.1) :
    List.Forall₂ (BodyAt test cat primary privAt np lsB keys) cs outs := by
  induction h with
  | nil => exact .nil
  | cons hb tail ih => exact .cons ⟨_, _, hb, final.before tail.delta.1⟩ (ih final)

theorem Queue.positions {q outs reg'} (h : Queue test cat primary privAt np lsB reg q outs reg')
    (final : KeysAt keys reg') :
    ∃ added, reg' = reg ++ added ∧
      List.Forall₂ (List.Forall₂ (BodyAt test cat primary privAt np lsB keys))
        (q ++ added.map Entry.bodies) outs := by
  induction h with
  | done => exact ⟨List.nil, by simp, .nil⟩
  | @step item rest outs outss reg₀ reg₁ q₁ regF hc _ ih =>
    obtain ⟨a, ha, qa⟩ := hc.delta.1
    dsimp only at ha qa
    obtain ⟨b, hb, tail⟩ := ih final
    have mid : KeysAt keys reg₁ := by
      apply final.before (σ := (reg₁, List.nil)) (τ := (regF, b.map Entry.bodies))
      exact ⟨b, hb, rfl⟩
    refine ⟨a ++ b, by simp [ha, hb], .cons (hc.positions mid) ?_⟩
    simpa [qa] using tail

/-- Take the labelled constructor walk from the same witness that supplies the seeds,
the catalogue and the output rows. No inversion of the erased key is needed. -/
theorem KeyedDiscovery.positions {inputsAt} {w : DiscoveryAt SessionHead Pl} {levels}
    {ks : Fin w.registry.length → Key SessionHead Pl}
    (h : KeyedDiscovery inputsAt w np levels ks) :
    ∃ catalogue seeds outs entries,
      inputsAt catalogue seeds ∧ SessionDiscovery w np levels catalogue seeds outs entries ∧
      KeysAt ks entries ∧
      List.Forall₂ (List.Forall₂ (BodyAt sessionOccurs catalogue w.primary SessionHead.priv np levels ks))
        (seeds ++ entries.map Entry.bodies) outs := by
  obtain ⟨cat, seeds, outs, es, pin, run, hk⟩ := h
  have final : KeysAt ks es := by
    intro i
    have hi : i.val < w.registry.length := by simp [run.registry]
    exact ⟨hi, (hk ⟨i.val, hi⟩).choose_spec⟩
  obtain ⟨added, he, paths⟩ := run.run.positions final
  rw [List.nil_append] at he
  subst added
  exact ⟨_, _, _, _, pin, run, final, paths⟩

end Selections

section EmptyRegistry
variable {test : OccurrenceTest Hd} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv}

private theorem Extends.empty {σ τ : State Hd Pl} (h : Extends σ τ) (empty : τ.1 = List.nil) :
    σ.1 = List.nil := by
  obtain ⟨_, eq, _⟩ := h
  exact (List.append_eq_nil_iff.mp (eq.symm.trans empty)).1

private theorem Body.noalloc {cb e σ out τ} (h : Body test cat primary privAt np lsB cb e σ out τ)
    (empty : τ.1 = List.nil) : out = e ∧ τ = σ := by
  induction h with
  | hit _ _ sel =>
    cases sel with
    | existing a _ => exact absurd a.isLt (by simp [empty])
    | allocate _ _ lt =>
      have nil := (List.append_eq_nil_iff.mp empty).2
      rw [nil] at lt
      exact absurd lt (Nat.not_lt_zero _)
  | app _ _ b ih ih' | pi _ b ih ih' | lam _ b ih ih' =>
    obtain ⟨rfl, rfl⟩ := ih (b.extendsState.empty empty)
    obtain ⟨rfl, rfl⟩ := ih' empty
    exact ⟨rfl, rfl⟩
  | letE _ v b it iv ib =>
    have mid := b.extendsState.empty empty
    obtain ⟨rfl, rfl⟩ := it (v.extendsState.empty mid)
    obtain ⟨rfl, rfl⟩ := iv mid
    obtain ⟨rfl, rfl⟩ := ib empty
    exact ⟨rfl, rfl⟩
  | proj _ ih | mdata _ ih =>
    obtain ⟨rfl, rfl⟩ := ih empty
    exact ⟨rfl, rfl⟩
  | leaf => exact ⟨rfl, rfl⟩

private theorem Ctors.noalloc {cs σ outs τ} (h : Ctors test cat primary privAt np lsB cs σ outs τ)
    (empty : τ.1 = List.nil) : outs = cs ∧ τ = σ := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hb hr ih =>
    obtain ⟨rfl, rfl⟩ := hb.noalloc (hr.delta.1.empty empty)
    obtain ⟨rfl, rfl⟩ := ih empty
    exact ⟨rfl, rfl⟩

/-- At zero recorded auxiliaries the template skips discovery. The installing
run already left the entire annotated input queue unchanged. -/
theorem Queue.noalloc {reg q outs reg'} (h : Queue test cat primary privAt np lsB reg q outs reg')
    (empty : reg' = List.nil) : outs = q := by
  induction h with
  | done => rfl
  | step hc rest ih =>
    obtain ⟨_, eq, _⟩ := rest.align
    obtain ⟨rfl, eq⟩ := hc.noalloc (List.append_eq_nil_iff.mp (eq.symm.trans empty)).1
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    rw [ih empty]

theorem KeyedDiscovery.noalloc {inputsAt} {w : DiscoveryAt SessionHead Pl} {n levels keys}
    (h : KeyedDiscovery inputsAt w n levels keys) (empty : w.registry = List.nil) :
    w.outss = w.seeds := by
  obtain ⟨_, _, _, _, _, run, _⟩ := h
  have nil := List.map_eq_nil_iff.mp (run.registry.symm.trans empty)
  rw [run.outputs, run.inputs, run.run.noalloc nil]

end EmptyRegistry

end Leap.SessionTheory.Nested
