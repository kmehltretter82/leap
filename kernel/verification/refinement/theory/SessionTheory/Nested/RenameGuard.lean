module

public import SessionTheory.Nested.RenameKeys

/-!
# Occurrence tests on renamed inputs

Catalogue lookup follows constant heads. The session occurrence test also
checks projection owners and the supporting heads of literals.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested

variable {Hd Pl : Type} {f : Hd → Hd} {p : Pl → Pl} {D : Hd → Prop}

namespace Tree

theorem occurs_congr {e : Tree Hd} {a b : Hd → Prop}
    (h : ∀ x, e.Occurs (· = x) → (a x ↔ b x)) : e.Occurs a ↔ e.Occurs b := by
  induction e <;> simp only [Occurs, iff_self] at *
  case const => exact h _ rfl
  case app ih ih' | lam ih ih' | pi ih ih' =>
    exact or_congr (ih fun x hx => h x (.inl hx)) (ih' fun x hx => h x (.inr hx))
  case letE ih ih' ih'' =>
    exact or_congr (ih fun x hx => h x (.inl hx))
      (or_congr (ih' fun x hx => h x (.inr (.inl hx))) (ih'' fun x hx => h x (.inr (.inr hx))))
  case proj ih | mdata ih => exact ih h

theorem rename_occurs (f : Hd → Hd) (e : Tree Hd) (b : Hd → Prop) :
    (e.rename f).Occurs b ↔ e.Occurs (fun x => b (f x)) := by
  induction e <;> simp only [rename, Occurs, *, iff_self]

theorem rename_mentions {e : Tree Hd} {a b : Hd → Prop} {lit lit' : LiteralKind → Hd → Prop}
    (he : e.Within D) (test : ∀ x, D x → (b (f x) ↔ a x))
    (support : ∀ k, (∃ x, lit' k x ∧ b x) ↔ ∃ x, lit k x ∧ a x) :
    (e.rename f).erase.Mentions b lit' ↔ e.erase.Mentions a lit := by
  induction e <;> simp only [Within, rename, erase, DExpr.Mentions, iff_self] at *
  case const => exact test _ he
  case app ih ih' | lam ih ih' | pi ih ih' => exact or_congr (ih he.1) (ih' he.2)
  case letE ih ih' ih'' => exact or_congr (ih he.1) (or_congr (ih' he.2.1) (ih'' he.2.2))
  case proj ih => exact or_congr (test _ he.1) (ih he.2)
  case mdata ih => exact ih he
  case natLit | strLit | byteArrayLit => exact support _

theorem literal_test {a b : Hd → Prop} {lit lit' : LiteralKind → Hd → Prop}
    (image : ∀ k y, lit' k y ↔ ∃ x, lit k x ∧ f x = y)
    (test : ∀ k x, lit k x → (b (f x) ↔ a x)) (k : LiteralKind) :
    (∃ x, lit' k x ∧ b x) ↔ ∃ x, lit k x ∧ a x := by
  constructor
  · rintro ⟨y, hy, hb⟩
    obtain ⟨x, hx, rfl⟩ := (image k y).mp hy
    exact ⟨x, hx, (test k x hx).mp hb⟩
  · rintro ⟨x, hx, ha⟩
    exact ⟨f x, (image k _).mpr ⟨x, hx, rfl⟩, (test k x hx).mpr ha⟩

theorem spine_occurs {e d : Tree Hd} {x : Hd} (hd : d ∈ e.spine.2)
    (hx : d.Occurs (· = x)) : e.Occurs (· = x) := by
  induction e <;> simp only [spine, List.not_mem_nil, List.mem_append, List.mem_singleton] at hd
  case app ih _ =>
    rcases hd with hm | rfl
    · exact .inl (ih hm)
    · exact .inr hx

theorem rename_const_spine {e : Tree Hd} {y ls ys}
    (h : (e.rename f).spine = (.const y ls, ys)) :
    ∃ x xs, e.spine = (.const x ls, xs) ∧ y = f x ∧ ys = xs.map (rename f) := by
  rw [rename_spine] at h
  obtain ⟨hh, ht⟩ := Prod.mk.inj h
  generalize he : e.spine.1 = t at hh
  cases t <;> simp only [rename, reduceCtorEq, const.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  exact ⟨_, _, Prod.ext he rfl, rfl, ht.symm⟩

end Tree

variable {cat dest : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}

/-- Catalogue agreement includes negative lookups. The head domain is local
to the constants of this input, including its arguments. -/
def Readable (f : Hd → Hd) (p : Pl → Pl) (D : Hd → Prop)
    (cat dest : Catalogue Hd Pl) (e : Tree Hd) : Prop :=
  ∀ x, e.Occurs (· = x) → D x ∧ dest (f x) = (cat x).map (Container.rename f p)

theorem Reflects.test (hf : Reflects D f) (prim : ∀ h ∈ primary, D h)
    (priv : ∀ i, D (privAt i)) (fixed : ∀ i, f (privAt i) = privAt i)
    (n : Nat) (x : Hd) (hx : D x) :
    (f x ∈ primary.map f ∨ ∃ a, a < n ∧ privAt a = f x) ↔
      (x ∈ primary ∨ ∃ a, a < n ∧ privAt a = x) := by
  constructor
  · rintro (hm | ⟨a, ha, he⟩)
    · obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
      exact .inl (hf _ _ (prim y hy) hx eq ▸ hy)
    · exact .inr ⟨a, ha, hf _ _ (priv a) hx ((fixed a).trans he)⟩
  · rintro (hm | ⟨a, ha, rfl⟩)
    · exact .inl (List.mem_map_of_mem hm)
    · exact .inr ⟨a, ha, (fixed a).symm⟩

/-- At every allocation frontier, renaming preserves the predicate on a
candidate parameter. The predicate includes precisely the allocated private heads. -/
def GuardAgreement (test : OccurrenceTest Hd) (f : Hd → Hd)
    (primary : List Hd) (privAt : Nat → Hd) : Prop :=
  ∀ (n : Nat) (d : Tree Hd),
    test (fun x => x ∈ primary.map f ∨ ∃ i, i < n ∧ privAt i = x) (d.rename f) ↔
    test (fun x => x ∈ primary ∨ ∃ i, i < n ∧ privAt i = x) d

theorem rename_guard {test : OccurrenceTest Hd} {reg : List (Entry Hd Pl)} {args : List (Tree Hd)}
    (guard : GuardAgreement test f primary privAt) (n : Nat) :
    (∃ d ∈ (args.map (Tree.rename f)).take n,
      test (fun x => x ∈ primary.map f ∨ ∃ i, i < (reg.map (Entry.rename f p)).length ∧ privAt i = x) d) ↔
    ∃ d ∈ args.take n, test (fun x => x ∈ primary ∨ ∃ i, i < reg.length ∧ privAt i = x) d := by
  rw [← List.map_take, List.length_map]
  constructor
  · rintro ⟨d, hd, hx⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, (guard _ c).mp hx⟩
  · rintro ⟨d, hd, hx⟩
    exact ⟨_, List.mem_map_of_mem hd, (guard _ d).mpr hx⟩

end Leap.SessionTheory.Nested
