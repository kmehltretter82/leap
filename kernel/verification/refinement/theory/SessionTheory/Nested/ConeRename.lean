module

public import SessionTheory.Nested.ConeRun
public import SessionTheory.Nested.Positions

/-!
# Renaming from closure of the source catalogue and seeds

Erasure suffices for the domain checks. Catalogue reads themselves must
still agree on annotated containers, including the absent lookups.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {D : Hd → Prop} {P : Pl → Prop}
    {cat dest : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv} {reg regF : List (Entry Hd Pl)}
    {q outs : List (List (Tree Hd))}

theorem Entry.erase_cone (e : Entry Hd Pl) :
    EntryIn D P e.erase ↔ e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D := by
  simp only [EntryIn, erase, Key.erase, Key.Within, List.forall_mem_map, Tree.erase_cone,
    and_assoc]

theorem Container.erase_cone (ci : Container Hd Pl) :
    ContainerIn D P ci.erase ↔
      (∀ o ∈ ci.siblingOccs, P o) ∧ ∀ cs ∈ ci.siblingCtors, ∀ c ∈ cs, c.Within D := by
  simp only [ContainerIn, erase, List.forall_mem_map, Tree.erase_cone]

/-- Restricting the catalogue to an injectively renamed subfamily preserves
the common ordered sibling vector at every shared position. -/
theorem Coherent.image {f : Hd → Hd} {p : Pl → Pl} (h : Coherent cat)
    (inj : Function.Injective p)
    (origin : ∀ y c, dest y = some c → ∃ x a, cat x = some a ∧ c = a.rename f p) :
    Coherent dest := by
  constructor
  · intro y c hc
    obtain ⟨x, a, ha, rfl⟩ := origin y c hc
    simp only [Container.rename, List.getElem?_map, h.1 x a ha, Option.map_some]
  · intro y c z d hc hd j o hcj hdj
    obtain ⟨x, a, ha, rfl⟩ := origin y c hc
    obtain ⟨w, b, hb, rfl⟩ := origin z d hd
    simp only [Container.rename, List.getElem?_map, Option.map_eq_some_iff] at hcj hdj
    obtain ⟨i, hi, rfl⟩ := hcj
    obtain ⟨k, hk, he⟩ := hdj
    obtain rfl := inj he
    exact congrArg (List.map p) (h.2 x a w b ha hb j _ hi hk)

theorem MetadataFree.rename {rows : List (List (Tree SessionHead))} (h : MetadataFree rows)
    (f : SessionHead → SessionHead) : MetadataFree (rows.map (List.map (Tree.rename f))) := by
  intro cs hcs c hc
  obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hcs
  obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hc
  rw [Tree.rename_stripMetadata, h xs hx x hm]

theorem session_guard {f : SessionHead → SessionHead} (inj : Function.Injective f)
    (priv : ∀ i, f (.priv i) = .priv i)
    (nat : ∀ n ∈ natLiteralNames, f (.name n) = .name n)
    (str : ∀ n ∈ stringLiteralNames, f (.name n) = .name n)
    (heads : List SessionHead) : GuardAgreement sessionOccurs f heads SessionHead.priv := by
  intro n d
  have hf : Reflects (fun _ => True) f := fun _ _ _ _ eq => inj eq
  exact Tree.fixed_mentions nat str
    (fun x => hf.test (fun _ _ => trivial) (fun _ => trivial) priv n x trivial) d

variable {test : OccurrenceTest Hd} (lit : LiteralKind → Hd → Prop)
    (sound : ∀ a d, test a d → d.erase.Mentions a lit)
    (catalogue : ∀ x ci, cat x = some ci → D x → ContainerIn D P ci.erase)
    (priv : ∀ i, D (privAt i)) (coh : Coherent cat)
    (hr : ∀ e ∈ reg, e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D)
    (hq : ∀ cs ∈ q, ∀ c ∈ cs, c.Within D)

include lit sound catalogue priv coh hr hq

theorem Queue.cone (h : Queue test cat primary privAt np lsB reg q outs regF) :
    (∀ cs ∈ outs, ∀ c ∈ cs, c.Within D) ∧
    ∀ e ∈ regF, e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D := by
  have hc : ∀ x ci, eraseCatalogue cat x = some ci → D x → ContainerIn D P ci := by
    intro x ci he hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
    exact catalogue x a ha hx
  have run := (h.project lit sound coh).cone hc priv
  simp only [List.forall_mem_map, Tree.erase_cone, Entry.erase_cone] at run
  exact run hr hq

theorem Queue.rename_of_cone {f : Hd → Hd} {p : Pl → Pl}
    (h : Queue test cat primary privAt np lsB reg q outs regF)
    (hf : Reflects D f) (hp : Reflects P p) (guard : GuardAgreement test f primary privAt)
    (fixed : ∀ i, f (privAt i) = privAt i)
    (lookup : ∀ x, D x → dest (f x) = (cat x).map (Container.rename f p)) :
    Queue test dest (primary.map f) privAt np lsB (reg.map (Entry.rename f p))
      (q.map (List.map (Tree.rename f))) (outs.map (List.map (Tree.rename f)))
      (regF.map (Entry.rename f p)) := by
  have final := (h.cone lit sound catalogue priv coh hr hq).2
  have read (c : Tree Hd) (hc : c.Within D) : Readable f p D cat dest c :=
    fun x hx => ⟨hc.read hx, lookup x (hc.read hx)⟩
  exact h.rename hf hp guard fixed coh.1
    (fun cs hs c hc => read c (hq cs hs c hc))
    (fun e he c hc => read c ((final e (List.mem_of_mem_drop he)).2 c hc))
    (fun e he => (final e he).1)

end Leap.SessionTheory.Nested
