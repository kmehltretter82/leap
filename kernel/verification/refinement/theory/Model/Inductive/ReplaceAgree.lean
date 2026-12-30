module

public import Model.Inductive.Layout
public import SessionTheory.ListLemmas

/-!
# Replay of installed constructor trees

The projected run bounds the heads visited by discovery. At those heads, row extension
and name uniqueness preserve the complete annotated constructor inputs. Agreement of
the annotated walks fixes both the output references and the ordered registry.
-/

@[expose] public section

namespace Model

open Leap.SessionTheory
open Leap.EndStatement (RawUniv)

section ReplaceAgree

variable {Hd Pl : Type}

/-- Every constant head of the tree satisfies `Q`. -/
def DExprHeadsIn (Q : Hd → Prop) : DExpr Hd → Prop
  | .const hd _ => Q hd
  | .app f a => DExprHeadsIn Q f ∧ DExprHeadsIn Q a
  | .lam t b | .pi t b => DExprHeadsIn Q t ∧ DExprHeadsIn Q b
  | .letE t v b => DExprHeadsIn Q t ∧ DExprHeadsIn Q v ∧ DExprHeadsIn Q b
  | .proj _ _ s => DExprHeadsIn Q s
  | _ => True

variable {Q : Hd → Prop}

theorem DExprHeadsIn.spine :
    ∀ {e : DExpr Hd} {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)},
      DExprHeadsIn Q e → e.spine = (.const hd ls, args) → Q hd ∧ ∀ x ∈ args, DExprHeadsIn Q x
  | .app f a, hd, ls, args, ⟨hf, ha⟩, hs => by
    simp only [DExpr.spine] at hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    obtain ⟨hq, hxs⟩ := DExprHeadsIn.spine (e := f) (args := f.spine.2) hf (by rw [← h1])
    refine ⟨hq, fun x hx => ?_⟩
    rw [← h2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hxs x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ha
  | .const hd' _, hd, ls, args, h, hs => by
    simp only [DExpr.spine, Prod.mk.injEq, DExpr.const.injEq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact ⟨h, fun x hx => by cases hx⟩
  | .bound _, _, _, _, _, hs | .sort _, _, _, _, _, hs | .lam _ _, _, _, _, _, hs
  | .pi _ _, _, _, _, _, hs | .letE _ _ _, _, _, _, _, hs | .proj _ _ _, _, _, _, _, hs
  | .natLit _, _, _, _, _, hs | .strLit _, _, _, _, _, hs | .byteArrayLit _, _, _, _, _, hs => by simp [DExpr.spine] at hs

theorem DExprHeadsIn.lift (k : Nat) :
    ∀ {e : DExpr Hd} (d : Nat), DExprHeadsIn Q e → DExprHeadsIn Q (DExpr.lift k d e)
  | .bound _, _, _ | .sort _, _, _ | .natLit _, _, _ | .strLit _, _, _ | .byteArrayLit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app _ _, d, ⟨hf, ha⟩ => ⟨DExprHeadsIn.lift k d hf, DExprHeadsIn.lift k d ha⟩
  | .lam _ _, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k (d + 1) hb⟩
  | .pi _ _, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k (d + 1) hb⟩
  | .letE _ _ _, d, ⟨ht, hv, hb⟩ =>
    ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k d hv, DExprHeadsIn.lift k (d + 1) hb⟩
  | .proj _ _ s, d, h => DExprHeadsIn.lift k d (e := s) h

theorem DExprHeadsIn.instTerms {ds : List (DExpr Hd)} (hds : ∀ x ∈ ds, DExprHeadsIn Q x) :
    ∀ {e : DExpr Hd} (depth : Nat), DExprHeadsIn Q e → DExprHeadsIn Q (DExpr.instTerms ds depth e)
  | .bound i, depth, _ => by
    simp only [DExpr.instTerms]
    split
    · trivial
    · split
      · exact DExprHeadsIn.lift _ _ (hds _ (List.getElem_mem _))
      · trivial
  | .sort _, _, _ | .natLit _, _, _ | .strLit _, _, _ | .byteArrayLit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app f a, d, ⟨hf, ha⟩ => ⟨DExprHeadsIn.instTerms hds d hf, DExprHeadsIn.instTerms hds d ha⟩
  | .lam t b, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .pi t b, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .letE t v b, d, ⟨ht, hv, hb⟩ =>
    ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds d hv,
      DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .proj _ _ s, d, h => DExprHeadsIn.instTerms hds d (e := s) h

theorem DExprHeadsIn.copyLevels {ps : List Lean.Name} {ls : List RawUniv} :
    ∀ {e e' : DExpr Hd}, DExpr.copyLevels ps ls e = some e' → DExprHeadsIn Q e → DExprHeadsIn Q e'
  | .bound _, e', h, _ => by simp only [DExpr.copyLevels, Option.some.injEq] at h; subst h; trivial
  | .sort _, e', h, _ => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | .natLit _, e', h, _ | .strLit _, e', h, _ | .byteArrayLit _, e', h, _ => by
    simp only [DExpr.copyLevels, Option.some.injEq] at h; subst h; trivial
  | .const _ _, e', h, hq => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact hq
  | .app f a, e', h, ⟨hf, ha⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels hf' hf, DExprHeadsIn.copyLevels ha' ha⟩
  | .lam t b, e', h, ⟨ht, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hb' hb⟩
  | .pi t b, e', h, ⟨ht, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hb' hb⟩
  | .letE t v b, e', h, ⟨ht, hv, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hv' hv,
      DExprHeadsIn.copyLevels hb' hb⟩
  | .proj o i s, e', h, hs => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    exact DExprHeadsIn.copyLevels (e := s) (e' := s') hs' hs

theorem DExprHeadsIn.abstractParam {np cb : Nat} :
    ∀ {e e' : DExpr Hd} {inner : Nat}, DExpr.abstractParam np cb inner e = some e' →
      DExprHeadsIn Q e → DExprHeadsIn Q e'
  | .bound _, e', inner, h, _ => by
    simp only [DExpr.abstractParam] at h
    split at h
    · cases h; trivial
    · split at h
      · cases h
      · split at h
        · cases h; trivial
        · cases h
  | .sort _, e', _, h, _ | .natLit _, e', _, h, _ | .strLit _, e', _, h, _ | .byteArrayLit _, e', _, h, _ => by
    simp only [DExpr.abstractParam, Option.some.injEq] at h; subst h; trivial
  | .const _ _, e', _, h, hq => by
    simp only [DExpr.abstractParam, Option.some.injEq] at h; subst h; exact hq
  | .app f a, e', _, h, ⟨hf, ha⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam hf' hf, DExprHeadsIn.abstractParam ha' ha⟩
  | .lam t b, e', _, h, ⟨ht, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hb' hb⟩
  | .pi t b, e', _, h, ⟨ht, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hb' hb⟩
  | .letE t v b, e', _, h, ⟨ht, hv, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hv' hv,
      DExprHeadsIn.abstractParam hb' hb⟩
  | .proj o i s, e', _, h, hs => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', rfl⟩ := h
    exact DExprHeadsIn.abstractParam (e := s) (e' := s') hs' hs

theorem DExprHeadsIn.peelPis :
    ∀ (n : Nat) {e e' : DExpr Hd}, DExpr.peelPis n e = some e' → DExprHeadsIn Q e → DExprHeadsIn Q e'
  | 0, e, e', h, hq => by simp only [DExpr.peelPis, Option.some.injEq] at h; subst h; exact hq
  | n + 1, .pi _ b, e', h, ⟨_, hb⟩ => DExprHeadsIn.peelPis n h hb
  | n + 1, .bound _, _, h, _ | n + 1, .sort _, _, h, _ | n + 1, .const _ _, _, h, _
  | n + 1, .app _ _, _, h, _ | n + 1, .lam _ _, _, h, _ | n + 1, .letE _ _ _, _, h, _
  | n + 1, .proj _ _ _, _, h, _ | n + 1, .natLit _, _, h, _ | n + 1, .strLit _, _, h, _ | n + 1, .byteArrayLit _, _, h, _ => by
    simp [DExpr.peelPis] at h

/-- The heads of the bodies a run allocates at a hit. -/
theorem siblingsAt_heads {ls : List RawUniv} {ci : ContainerAt Hd Pl} {absDs : List (DExpr Hd)}
    {entries : List (AuxEntryAt Hd Pl)} (h : SiblingsAt ls ci absDs entries)
    (hcs : ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    (hds : ∀ x ∈ absDs, DExprHeadsIn Q x) :
    ∀ ent ∈ entries, ∀ bd ∈ ent.specializedCtorBodies, DExprHeadsIn Q bd := by
  obtain ⟨hso, hsc, hne, hper⟩ := h
  intro ent hent bd hbd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hent
  obtain ⟨_, hb⟩ := hper ⟨i, by omega⟩
  dsimp only at hb
  obtain ⟨ct, hct, ⟨peeled, copied, hp, hc, rfl⟩⟩ := List.Forall₂.mem_right hb _ hbd
  exact DExprHeadsIn.instTerms hds 0
    (DExprHeadsIn.copyLevels hc (DExprHeadsIn.peelPis _ hp
      (hcs _ (List.getElem_mem _) ct hct)))

variable {c₁ : Hd → Option (ContainerAt Hd Pl)} {primary : List Hd} {privAt : Nat → Hd}
  {litSupport : Leap.SessionTheory.LiteralKind → Hd → Prop} {np : Nat} {lsB : List RawUniv}

/-- The arguments of a hit have their heads in `Q`. -/
theorem containerHit_args_heads {reg : List (AuxEntryAt Hd Pl)} {e : DExpr Hd}
    (he : DExprHeadsIn Q e) {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)}
    {ci : ContainerAt Hd Pl} (h : ContainerHit c₁ primary privAt litSupport reg e hd ls args ci) :
    Q hd ∧ ∀ x ∈ args, DExprHeadsIn Q x :=
  DExprHeadsIn.spine he h.1

theorem absDs_heads {np cb : Nat} {args : List (DExpr Hd)} {k : Nat} {absDs : List (DExpr Hd)}
    (hargs : ∀ x ∈ args, DExprHeadsIn Q x)
    (h : (args.take k).mapM (DExpr.abstractParam np cb 0) = some absDs) :
    ∀ x ∈ absDs, DExprHeadsIn Q x := by
  have hp : ∀ x ∈ args.take k, DExprHeadsIn Q x :=
    fun x hx => hargs x (List.mem_of_mem_take hx)
  generalize args.take k = xs at hp h
  induction xs generalizing absDs with
  | nil => simp at h; subst absDs; simp
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact DExprHeadsIn.abstractParam hy (hp _ List.mem_cons_self)
    · exact ih (fun _ hm => hp _ (List.mem_cons_of_mem _ hm)) hys _ hz

section AnnotatedReplay

open Leap.SessionTheory.Nested

theorem DExprHeadsIn.occurs {e : Tree Hd} {hd : Hd}
    (heads : DExprHeadsIn Q e.erase) (hit : e.Occurs (· = hd)) : Q hd := by
  induction e <;> simp only [Tree.erase, Tree.Occurs, DExprHeadsIn] at *
  all_goals first | subst_vars; assumption | tauto

private def HeadsState (Q : Hd → Prop) (R : AuxEntryAt Hd Pl → Prop) (s : RunState Hd Pl) : Prop :=
  (∀ e ∈ s.1, R e) ∧
  ∀ cs ∈ s.2, ∀ c ∈ cs, DExprHeadsIn Q c

variable (closed : ∀ hd ci, Q hd → c₁ hd = some ci →
  ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)

include closed

private theorem positive_heads {cb e out σ τ} {R : AuxEntryAt Hd Pl → Prop}
    (record : ∀ ent, (∀ b ∈ ent.specializedCtorBodies, DExprHeadsIn Q b) → R ent)
    (h : Positive c₁ primary privAt litSupport np lsB cb e σ out τ)
    (he : DExprHeadsIn Q e) (hs : HeadsState Q R σ) : HeadsState Q R τ := by
  induction h with
  | hit hh ha delta _ =>
    obtain ⟨hq, hargs⟩ := containerHit_args_heads he hh
    rcases delta with ⟨rfl, _⟩ | ⟨es, sibs, _, rfl⟩
    · exact hs
    have bodies := siblingsAt_heads sibs (closed _ _ hq hh.2.1) (absDs_heads hargs ha)
    constructor
    · intro ent hm
      exact (List.mem_append.mp hm).elim (hs.1 ent) (fun h => record ent (bodies ent h))
    · intro cs hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hs.2 cs hm
      obtain ⟨ent, he, rfl⟩ := List.mem_map.mp hm
      exact bodies ent he
  | app _ _ ih ih' | lam _ _ ih ih' | pi _ _ ih ih' => exact ih' he.2 (ih he.1 hs)
  | letE _ _ _ it iv ib => exact ib he.2.2 (iv he.2.1 (it he.1 hs))
  | proj _ ih => exact ih he hs
  | leaf => exact hs

/-- New work at the cursor only depends on the current input and the
catalogue. No hypothesis on bodies of previously allocated entries is needed. -/
theorem positive_queue_heads {cb e out σ τ}
    (h : Positive c₁ primary privAt litSupport np lsB cb e σ out τ)
    (he : DExprHeadsIn Q e) (hq : ∀ cs ∈ σ.2, ∀ c ∈ cs, DExprHeadsIn Q c) :
    ∀ cs ∈ τ.2, ∀ c ∈ cs, DExprHeadsIn Q c :=
  (positive_heads closed (R := fun _ => True) (fun _ _ => trivial) h he ⟨fun _ _ => trivial, hq⟩).2

private theorem positiveCtors_heads {cs outs σ τ}
    (h : PositiveCtors c₁ primary privAt litSupport np lsB cs σ outs τ)
    (hc : ∀ c ∈ cs, DExprHeadsIn Q c)
    (hs : HeadsState Q (fun e => ∀ b ∈ e.specializedCtorBodies, DExprHeadsIn Q b) σ) :
    HeadsState Q (fun e => ∀ b ∈ e.specializedCtorBodies, DExprHeadsIn Q b) τ := by
  induction h with
  | nil => exact hs
  | cons hb _ ih =>
    exact ih (fun _ hm => hc _ (List.mem_cons_of_mem _ hm))
      (positive_heads closed (fun _ h => h) hb (hc _ List.mem_cons_self) hs)

/-- Only heads reachable from the original seeds and sibling constructors can be
queried during replay. No uniqueness of the erased keys is used. -/
theorem positiveQueue_heads {reg q outs reg'}
    (h : PositiveQueue c₁ primary privAt litSupport np lsB reg q outs reg')
    (hr : ∀ e ∈ reg, ∀ b ∈ e.specializedCtorBodies, DExprHeadsIn Q b)
    (hq : ∀ cs ∈ q, ∀ c ∈ cs, DExprHeadsIn Q c) :
    ∀ e ∈ reg', ∀ b ∈ e.specializedCtorBodies, DExprHeadsIn Q b := by
  induction h with
  | done => exact hr
  | step hc _ ih =>
    have step := positiveCtors_heads closed hc (hq _ List.mem_cons_self)
      ⟨hr, fun _ hm => hq _ (List.mem_cons_of_mem _ hm)⟩
    exact ih step.1 step.2

end AnnotatedReplay

section InstalledReplay

open Leap.SessionTheory.Nested

/-- Two positive runs over the same installed constructors agree on the ordered
full keys and on every private reference in the projected outputs. -/
theorem installed_replay {prior roots after : List Row}
    (sub : ∀ r ∈ prior, r ∈ after) (installed : ∀ r ∈ roots, r ∈ after)
    (nd : (after.map Row.name).Nodup) {primary : List SessionHead} {np levels}
    {cat cat' : SessionHead → Option (ContainerAt SessionHead Name)} {seeds reg reg' outs outs'}
    {keys : FullKeys reg} {keys' : FullKeys reg'}
    (h : KeyedDiscovery (InstalledInputs prior roots primary np)
      ⟨primary, cat, seeds, reg, outs⟩ np levels keys)
    (h' : KeyedDiscovery (InstalledInputs after after primary np)
      ⟨primary, cat', seeds, reg', outs'⟩ np levels keys')
    {Q : SessionHead → Prop}
    (same : ∀ hd, Q hd → cat hd = cat' hd)
    (closed : ∀ hd ci, Q hd → cat hd = some ci →
      ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    (start : ∀ item ∈ seeds, ∀ ct ∈ item, DExprHeadsIn Q ct) :
    outs' = outs ∧ reg' = reg ∧
      ∀ (i : Fin reg'.length) (j : Fin reg.length), i.val = j.val → keys' i = keys j := by
  have allocated := positiveQueue_heads closed h.project (by simp) start
  obtain ⟨cat₁, xs, _, es, inputs, run, hk⟩ := h
  obtain ⟨cat₂, ys, _, es', inputs', run', hk'⟩ := h'
  have agree : ∀ c : Tree SessionHead, DExprHeadsIn Q c.erase → ∀ hd, c.Occurs (· = hd) →
      eraseCatalogue cat₁ hd = eraseCatalogue cat₂ hd := by
    intro c heads hd occ
    exact (congrFun run.containers.symm hd).trans
      ((same hd (heads.occurs occ)).trans (congrFun run'.containers hd))
  have seedHeads : ∀ cs ∈ xs, ∀ c ∈ cs, DExprHeadsIn Q c.erase := by
    intro cs hcs c hc
    have eq : seeds = xs.map (List.map Tree.erase) := run.inputs
    rw [eq] at start
    exact start _ (List.mem_map_of_mem hcs) _ (List.mem_map_of_mem hc)
  have bodyHeads : ∀ e ∈ es, ∀ c ∈ e.bodies, DExprHeadsIn Q c.erase := by
    intro e he c hc
    have eq : reg = es.map Leap.SessionTheory.Nested.Entry.erase := run.registry
    change ∀ ent ∈ reg, ∀ b ∈ ent.specializedCtorBodies, DExprHeadsIn Q b at allocated
    rw [eq] at allocated
    exact allocated _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem hc)
  obtain ⟨rfl, rfl⟩ := inputs.replay sub installed nd inputs' run.coherent run.run run'.run
    (fun cs hcs c hc => agree c (seedHeads cs hcs c hc))
    (fun e he c hc => agree c (bodyHeads e he c hc))
  refine ⟨run'.outputs.trans run.outputs.symm, run'.registry.trans run.registry.symm, ?_⟩
  intro i j eq
  obtain ⟨hi, hi'⟩ := hk' i
  obtain ⟨hj, hj'⟩ := hk j
  rw [hi', hj']
  cases i; cases j; simp only at eq; subst_vars; rfl

end InstalledReplay

end ReplaceAgree

/-! ### Two container catalogues over nested row lists agree on what both query -/

section CatalogueAgree

/-- The names a catalogue queries. -/
def catalogueQueried (containers : List (Name × ContainerAt SessionHead Name))
    (seeds : List (List (DExpr SessionHead))) : List Name :=
  (seeds.flatten ++ containers.flatMap fun (_, ci) => ci.siblingCtors.flatten).flatMap DExpr.constNames

theorem dexprHeadsIn_of_constNames {Q : Name → Prop} :
    ∀ (e : DExpr SessionHead), (∀ n ∈ DExpr.constNames e, Q n) →
      DExprHeadsIn (fun hd => match hd with | .name n => Q n | .priv _ => True) e
  | .const (.name n) _, h => h n (by simp [DExpr.constNames])
  | .const (.priv _) _, _ => trivial
  | .bound _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ | .byteArrayLit _, _ => trivial
  | .app f a, h => ⟨dexprHeadsIn_of_constNames f fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames a fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .lam t b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .pi t b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .letE t v b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames v fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .proj _ _ s, h => dexprHeadsIn_of_constNames s fun n hn => h n (by simp [DExpr.constNames, hn])

theorem find?_fst_eq_some {containers : List (Name × ContainerAt SessionHead Name)}
    (hnd : (containers.map Prod.fst).Nodup) {n : Name} {ci : ContainerAt SessionHead Name}
    (hmem : (n, ci) ∈ containers) : (containers.find? (·.1 == n)).map Prod.snd = some ci := by
  induction containers with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.find?_cons_of_pos (by simp)]; rfl
    · have hne : x.1 ≠ n := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hmem

theorem find?_fst_none {containers : List (Name × ContainerAt SessionHead Name)} {n : Name}
    (h : n ∉ containers.map Prod.fst) : (containers.find? (·.1 == n)).map Prod.snd = none := by
  induction containers with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.find?_cons_of_neg (by simpa using Ne.symm h.1)]
    exact ih h.2

theorem find?_fst_mem {containers : List (Name × ContainerAt SessionHead Name)} {n : Name}
    {ci : ContainerAt SessionHead Name}
    (h : (containers.find? (·.1 == n)).map Prod.snd = some ci) : (n, ci) ∈ containers := by
  induction containers with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : x.1 = n
    · rw [List.find?_cons_of_pos (by simpa using hx)] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨xn, xci⟩ := x
      simp only at hx h; subst hx h
      exact List.mem_cons_self
    · rw [List.find?_cons_of_neg (by simpa using hx)] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem row_eq_of_name {rows : List Row} (hnd : (rows.map (·.name)).Nodup) {r₁ r₂ : Row}
    (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) : r₁ = r₂ :=
  List.inj_on_of_nodup_map hnd h₁ h₂ hnm

/-- Two catalogue entries at one name, over nested row lists with distinct names, are equal. -/
theorem catalogue_entry_eq {rows₁ rows₂ : List Row} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    (hnd : (rows₂.map (·.name)).Nodup)
    (hallnd : ∀ r ∈ rows₂, ∀ np ni cs rec nst all res idx imp isK hasProj hasEta large,
      r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large → all.Nodup)
    {prim₁ prim₂ : List Name} {cont₁ cont₂ : List (Name × ContainerAt SessionHead Name)}
    {seeds₁ seeds₂ : List (List (DExpr SessionHead))}
    (h₁ : ContainerCatalogueT rows₁ prim₁ cont₁ seeds₁) (h₂ : ContainerCatalogueT rows₂ prim₂ cont₂ seeds₂)
    {n : Name} {ci₁ ci₂ : ContainerAt SessionHead Name}
    (hm₁ : (n, ci₁) ∈ cont₁) (hm₂ : (n, ci₂) ∈ cont₂) : ci₁ = ci₂ := by
  have hc₁ := h₁.2.2.1 _ hm₁
  have hc₂ := h₂.2.2.1 _ hm₂
  dsimp only at hc₁ hc₂
  obtain ⟨ho₁, hso₁, hsc₁, hlp₁, hsi₁, hself₁, ⟨r₁, hr₁, hn₁, hp₁, _, _, ni₁, cs₁, rc₁, nst₁, res₁, id₁, imp₁, isK₁, hp1, he1, lg1, hk₁⟩,
    hsib₁⟩ := hc₁
  obtain ⟨ho₂, hso₂, hsc₂, hlp₂, hsi₂, hself₂, ⟨r₂, hr₂, hn₂, hp₂, _, _, ni₂, cs₂, rc₂, nst₂, res₂, id₂, imp₂, isK₂, hp2, he2, lg2, hk₂⟩,
    hsib₂⟩ := hc₂
  have hrr : r₁ = r₂ := row_eq_of_name hnd (hsub _ hr₁) hr₂ (hn₁.trans hn₂.symm)
  subst hrr
  rw [hk₁] at hk₂
  simp only [Kind.former.injEq] at hk₂
  obtain ⟨hnp, -, -, -, -, hocc, -⟩ := hk₂
  have hlev : ci₁.levelParams = ci₂.levelParams := hp₁.symm.trans hp₂
  have hallNd := hallnd _ (hsub _ hr₁) _ _ _ _ _ _ _ _ _ _ _ _ _ hk₁
  have hsort : ci₁.sortIdx = ci₂.sortIdx := by
    have e₁ := List.getElem?_eq_some_iff.mp hself₁
    have e₂ := List.getElem?_eq_some_iff.mp hself₂
    obtain ⟨l₁, g₁⟩ := e₁
    obtain ⟨l₂, g₂⟩ := e₂
    have : ci₁.siblingOccs[ci₁.sortIdx] = ci₁.siblingOccs[ci₂.sortIdx]'(by rw [hocc]; exact l₂) := by
      rw [g₁]; simp only [hocc]; exact g₂.symm
    exact (List.Nodup.getElem_inj_iff hallNd).mp this
  have hns : ci₁.nsorts = ci₂.nsorts := by rw [← hso₁, ← hso₂, hocc]
  have hctors : ci₁.siblingCtors = ci₂.siblingCtors := by
    apply List.ext_getElem (by rw [hsc₁, hsc₂, hns])
    intro j hj₁ hj₂
    obtain ⟨hsb₁, hct₁, rs₁, hrs₁, hrsn₁, _, _, _, ni₁', cs₁', _, _, _, _, _, _, _, _, _, hrk₁, hcl₁, hcs₁⟩ :=
      hsib₁ ⟨j, by omega⟩
    obtain ⟨hsb₂, hct₂, rs₂, hrs₂, hrsn₂, _, _, _, ni₂', cs₂', _, _, _, _, _, _, _, _, _, hrk₂, hcl₂, hcs₂⟩ :=
      hsib₂ ⟨j, by omega⟩
    have hsibEq : rs₁ = rs₂ := row_eq_of_name hnd (hsub _ hrs₁) hrs₂ (by
      rw [hrsn₁, hrsn₂]; simp only [hocc])
    subst hsibEq
    rw [hrk₁] at hrk₂
    simp only [Kind.former.injEq] at hrk₂
    obtain ⟨-, -, hcsEq, -⟩ := hrk₂
    subst hcsEq
    apply List.ext_getElem (by rw [← hcl₁, ← hcl₂])
    intro k hk₁' hk₂'
    obtain ⟨rc₁', hrc₁, hrcn₁, _, _, _, nf₁, _, ht₁⟩ := hcs₁ ⟨k, by rw [hcl₁]; exact hk₁'⟩
    obtain ⟨rc₂', hrc₂, hrcn₂, _, _, _, nf₂, _, ht₂⟩ := hcs₂ ⟨k, by rw [hcl₂]; exact hk₂'⟩
    have hrc : rc₁' = rc₂' := row_eq_of_name hnd (hsub _ hrc₁) hrc₂ (hrcn₁.trans hrcn₂.symm)
    subst hrc
    rw [ht₁] at ht₂
    exact Option.some.inj ht₂
  have hnl : ci₁.nlevels = ci₂.nlevels := by rw [← hlp₁, ← hlp₂, hlev]
  have hoc : ci₁.occ = ci₂.occ := ho₁.trans ho₂.symm
  cases ci₁; cases ci₂
  rw [ContainerAt.mk.injEq]
  exact ⟨hoc, hsort, hns, hnl, hnp, hocc, hlev, hctors⟩

/-- Two catalogues over nested row lists with distinct names look up the same container at every
name both query. -/
theorem catalogue_find_agree {rows₁ rows₂ : List Row} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    (hnd : (rows₂.map (·.name)).Nodup)
    (hallnd : ∀ r ∈ rows₂, ∀ np ni cs rec nst all res idx imp isK hasProj hasEta large,
      r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large → all.Nodup)
    {prim : List Name} {cont₁ cont₂ : List (Name × ContainerAt SessionHead Name)}
    {seeds₁ seeds₂ : List (List (DExpr SessionHead))}
    (h₁ : ContainerCatalogueT rows₁ prim cont₁ seeds₁) (h₂ : ContainerCatalogueT rows₂ prim cont₂ seeds₂)
    {n : Name} (hq₁ : n ∈ catalogueQueried cont₁ seeds₁) (hq₂ : n ∈ catalogueQueried cont₂ seeds₂) :
    (cont₁.find? (·.1 == n)).map Prod.snd = (cont₂.find? (·.1 == n)).map Prod.snd := by
  by_cases hk₁ : n ∈ cont₁.map Prod.fst <;> by_cases hk₂ : n ∈ cont₂.map Prod.fst
  · obtain ⟨⟨_, ci₁⟩, hm₁, rfl⟩ := List.mem_map.mp hk₁
    obtain ⟨⟨n₂, ci₂⟩, hm₂, hn₂⟩ := List.mem_map.mp hk₂
    simp only at hn₂; subst hn₂
    rw [find?_fst_eq_some h₁.1 hm₁, find?_fst_eq_some h₂.1 hm₂,
      catalogue_entry_eq hsub hnd hallnd h₁ h₂ hm₁ hm₂]
  · exfalso
    obtain ⟨⟨_, ci₁⟩, hm₁, rfl⟩ := List.mem_map.mp hk₁
    have hnp : _ ∉ prim := fun hp => h₁.2.1 _ hp hk₁
    obtain ⟨r, hr, hrn, hrk⟩ := h₂.2.2.2 _ hq₂ hnp hk₂
    have hc₁ := h₁.2.2.1 _ hm₁
    dsimp only at hc₁
    obtain ⟨_, _, _, _, _, _, ⟨r₁, hr₁, hn₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk₁'⟩, _⟩ := hc₁
    have hrr := row_eq_of_name hnd (hsub _ hr₁) hr (hn₁.trans hrn.symm)
    subst hrr
    rw [hk₁'] at hrk; cases hrk
  · exfalso
    obtain ⟨⟨_, ci₂⟩, hm₂, rfl⟩ := List.mem_map.mp hk₂
    have hnp : _ ∉ prim := fun hp => h₂.2.1 _ hp hk₂
    obtain ⟨r, hr, hrn, hrk⟩ := h₁.2.2.2 _ hq₁ hnp hk₁
    have hc₂ := h₂.2.2.1 _ hm₂
    dsimp only at hc₂
    obtain ⟨_, _, _, _, _, _, ⟨r₂, hr₂, hn₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk₂'⟩, _⟩ := hc₂
    have hrr := row_eq_of_name hnd (hsub _ hr) hr₂ (hrn.trans hn₂.symm)
    subst hrr
    rw [hk₂'] at hrk; cases hrk
  · rw [find?_fst_none hk₁, find?_fst_none hk₂]

end CatalogueAgree

end Model
