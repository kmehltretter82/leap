module

public import Model.Inductive.Generate
public import Model.Reserved

/-!
# Inductive block freshness, positive layout, support checks, and `BlockRows`

`BlockFresh`, `blockFresh_of_freshName`, `reservedOK_inductive_rows_indep`, `GadgetsOK`,
`ContainerCatalogueT`, `FieldWalkT`, `ScopedT`, `BinderScopeT`, `ExitAtT`, `recIdsBeforeT`,
`OpenedCtorT`, `FieldWalkAtT`, `Term.UniformOccs`, `UniformOccsOK`, `GroupPartition`,
`MentionsPriv`, `GroupOrderOK`, `ZeroCheckNestedOK`, `BlockLayoutPos`, `BlockUnsafeLayout`,
and `BlockRows`.
-/

@[expose] public section

namespace Model

open Leap.EndStatement (RawUniv)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  natLiteralNames stringLiteralNames byteArrayLiteralNames)

/-! ### Freshness and `ReservedOK` row-independence -/

/-- Negative / freshness conditions on `rows₀` and `flagged` (in `BlockRows` only, never in
`BlockCheckEv`). -/
def BlockFresh (rows₀ : List Row) (flagged : List Name) (rs : List Row) : Prop :=
  (rs.map (·.name)).Nodup ∧
  ∀ r ∈ rs, r.name ≠ .anonymous ∧
    r.name ∉ rows₀.map (·.name) ∧
    r.name ∉ flagged ∧
    ¬ IsGeneratedRecName rows₀ r.name

/-- Bridge from `FreshName` to `BlockFresh` (note: the flagged-name expression is definitionally
`Model.flaggedNames before`). -/
theorem blockFresh_of_freshName {before : List Entry} {rs : List Row}
    (hnd : (rs.map (·.name)).Nodup) (hfr : ∀ r ∈ rs, FreshName before r.name) :
    BlockFresh (logical before)
      (((allRows before).filter fun r => r.unsafeFlag || r.partialFlag).map (·.name)) rs := by
  refine ⟨hnd, fun r hr => ?_⟩
  have h := hfr r hr
  refine ⟨h.1, h.not_mem_logical, ?_, ?_⟩
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨r', hr', heq⟩ := hmem
    exact h.2.1 (heq ▸ List.mem_map_of_mem (List.mem_filter.mp hr').1)
  · intro hgen
    obtain ⟨r', hr', rest⟩ := hgen
    exact h.2.2 ⟨r', (List.mem_filter.mp hr').1, rest⟩

/-- For an inductive former, constructor, or recursor row, `ReservedOK` is independent of `rows`. -/
theorem reservedOK_inductive_rows_indep {rows₁ rows₂ : List Row} {r : Row}
    (hk : (∃ np ni cs rec nst all res idx imp isK hasProj hasEta large,
            r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large) ∨
          (∃ ind np nf, r.kind = .ctor ind np nf) ∨
          (∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind)) :
    ReservedOK rows₁ r ↔ ReservedOK rows₂ r := by
  have hneAx : r.kind ≠ .axiom := by
    rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
      rw [h] <;> nofun
  by_cases h1 : r.name = `propext
  · simp [ReservedOK, h1, hneAx]
  by_cases h2 : r.name = `Classical.choice
  · simp [ReservedOK, h2, hneAx]
  by_cases h3 : r.name = `Quot.sound
  · simp [ReservedOK, h3, hneAx]
  by_cases h4 : r.name = `Lean.trustCompiler
  · simp [ReservedOK, h4, hneAx]
  simp only [ReservedOK, h1, h2, h3, h4, ↓reduceIte]

/-! ### Peeling leading `.pi` binders of an open tree -/

/-- Peel `k` leading `.pi` binders on an `OpenTerm` (purely syntactic). -/
def OpenTerm.peelPis : Nat → OpenTerm → Option OpenTerm
  | 0, t => some t
  | n + 1, .pi _ b => OpenTerm.peelPis n b
  | _ + 1, _ => none

theorem openTerm_peelPis_of_toClosedDExpr :
    ∀ (n : Nat) {t : OpenTerm} {d bodyD : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d →
      DExpr.peelPis n d = some bodyD →
      ∃ b, OpenTerm.peelPis n t = some b ∧ OpenTerm.toClosedDExpr b = some bodyD
  | 0, _, _, _, h1, h2 => by
    simp only [DExpr.peelPis, Option.some.injEq] at h2; subst h2
    exact ⟨_, rfl, h1⟩
  | n + 1, .pi _ b, _, _, h1, h2 => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    obtain ⟨_, _, dB, hdB, rfl⟩ := h1
    simp only [DExpr.peelPis] at h2
    exact openTerm_peelPis_of_toClosedDExpr n hdB h2
  | _ + 1, .bound _, _, _, h1, h2 | _ + 1, .free _, _, _, h1, h2
  | _ + 1, .sort _, _, _, h1, h2 | _ + 1, .const _ _, _, _, h1, h2
  | _ + 1, .app _ _, _, _, h1, h2 | _ + 1, .lam _ _, _, _, h1, h2
  | _ + 1, .letE _ _ _ _, _, _, h1, h2 | _ + 1, .proj _ _ _, _, _, h1, h2
  | _ + 1, .natLit _, _, _, h1, h2 | _ + 1, .strLit _, _, _, h1, h2 | _ + 1, .byteArrayLit _, _, _, h1, h2 => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
    first
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; cases h2)
    | (obtain ⟨_, _, _, _, rfl⟩ := h1)

/-! ### Positive helpers in `BlockLayoutPos` -/

def Kind.isFormer : Kind → Bool
  | .former _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- All `.name n` constant heads occurring in a `DExpr SessionHead`. -/
def DExpr.constNames : DExpr SessionHead → List Name
  | .const (.name n) _ => [n]
  | .app f a => constNames f ++ constNames a
  | .lam t b | .pi t b => constNames t ++ constNames b
  | .letE t v b => constNames t ++ constNames v ++ constNames b
  | .proj _ _ s => constNames s
  | _ => []

/-- The domain of the `k`-th leading Π node of a `DExpr`. -/
def DExpr.piDomainAt {Hd : Type} : DExpr Hd → Nat → Option (DExpr Hd)
  | .pi d _, 0 => some d
  | .pi _ b, k + 1 => piDomainAt b k
  | _, _ => none

/-- Strictly positive gadget-shape witness in `rows₀`. -/
def GadgetsOK (rows₀ : List Row) (unary binary : List Name) : Prop :=
  (∀ n ∈ unary, ∃ r ∈ rows₀, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    ∃ p h, r.params = [p] ∧ r.kind = .definition (.lam (.sort (.param p)) (.bound 0)) h) ∧
  (∀ n ∈ binary, ∃ r ∈ rows₀, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    ∃ p A h, r.params = [p] ∧ r.kind = .definition (.lam (.sort (.param p)) (.lam A (.bound 1))) h)

/-- Strictly positive container catalogue in `rows₀` for nested discovery. -/
def ContainerCatalogueT (rows₀ : List Row) (primaryNames : List Name)
    (containers : List (Name × ContainerAt SessionHead Name))
    (seeds : List (List (DExpr SessionHead))) : Prop :=
  (containers.map Prod.fst).Nodup ∧
  (∀ n ∈ primaryNames, n ∉ containers.map Prod.fst) ∧
  (∀ nc ∈ containers,
    let (n, ci) := nc
    ci.occ = n ∧ ci.siblingOccs.length = ci.nsorts ∧ ci.siblingCtors.length = ci.nsorts ∧
    ci.levelParams.length = ci.nlevels ∧ ci.sortIdx < ci.nsorts ∧
    ci.siblingOccs[ci.sortIdx]? = some n ∧
    (∃ r ∈ rows₀, r.name = n ∧ r.params = ci.levelParams ∧
      r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ ni cs rec nst res idx imp isK hasProj hasEta large,
        r.kind = .former ci.nparams ni cs rec nst ci.siblingOccs res idx imp isK hasProj hasEta large) ∧
    ∀ j : Fin ci.nsorts,
      ∃ (hsib : j.val < ci.siblingOccs.length) (hct : j.val < ci.siblingCtors.length),
      let sibName := ci.siblingOccs[j.val]'hsib
      let ctTrees := ci.siblingCtors[j.val]'hct
      ∃ rsib ∈ rows₀, rsib.name = sibName ∧ rsib.params = ci.levelParams ∧
        rsib.unsafeFlag = false ∧ rsib.partialFlag = false ∧
        ∃ ni cs rec nst res idx imp isK hasProj hasEta large,
          rsib.kind = .former ci.nparams ni cs rec nst ci.siblingOccs res idx imp isK hasProj hasEta large ∧
          ∃ hcsLen : cs.length = ctTrees.length,
          ∀ k : Fin cs.length,
            ∃ rc ∈ rows₀, rc.name = cs[k.val] ∧ rc.params = ci.levelParams ∧
              rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
              ∃ nf, rc.kind = .ctor sibName ci.nparams nf ∧
                OpenTerm.toClosedDExpr rc.type.toOpen = some (ctTrees[k.val]'(hcsLen ▸ k.isLt))) ∧
  let queried := (seeds.flatten ++ containers.flatMap fun (_, ci) => ci.siblingCtors.flatten).flatMap
    DExpr.constNames
  ∀ n ∈ queried, n ∉ primaryNames → n ∉ containers.map Prod.fst →
    ∃ r ∈ rows₀, r.name = n ∧ r.kind.isFormer = false

/-- Recover constructor types in the order of the installed former's constructor list.
The projection to the row type retains the let flag, including in peeled parameters. -/
def InstalledCtors (rows : List Row) (np : Nat) (owner : SessionHead)
    (trees : List (Leap.SessionTheory.Nested.Tree SessionHead)) : Prop :=
  ∃ rf ∈ rows, owner = .name rf.name ∧
    ∃ ni cs rec nst all res idx imp isK hasProj hasEta large,
      rf.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large ∧
      List.Forall₂ (fun cn tree =>
        ∃ rc ∈ rows, rc.name = cn ∧ (∃ nf, rc.kind = .ctor rf.name np nf) ∧
          rc.ctorTree = some tree ∧ OpenTerm.ofKeyTree tree = rc.type.toOpen) cs trees

/-- Installation takes seeds from the rows being installed. Replay takes them from
the predecessor. Every catalogue entry reads every sibling from the predecessor. -/
def InstalledInputs (prior roots : List Row) (primary : List SessionHead) (np : Nat)
    (cat : Leap.SessionTheory.Nested.Catalogue SessionHead Name)
    (seeds : List (List (Leap.SessionTheory.Nested.Tree SessionHead))) : Prop :=
  List.Forall₂ (fun owner bodies =>
    ∃ trees, InstalledCtors roots np owner trees ∧
      trees.mapM (Leap.SessionTheory.Nested.Tree.peelPis np) = some bodies) primary seeds ∧
  ∀ hd ci, cat hd = some ci →
    List.Forall₂ (fun n => InstalledCtors prior ci.nparams (.name n)) ci.siblingOccs ci.siblingCtors

private theorem paired_unique {α β : Type} {R S : α → β → Prop}
    (unique : ∀ a x y, R a x → S a y → x = y)
    {as : List α} {xs ys : List β} (hx : List.Forall₂ R as xs) (hy : List.Forall₂ S as ys) :
    xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons h _ ih =>
    cases hy with
    | cons h' hs => exact congrArg₂ List.cons (unique _ _ _ h h') (ih hs)

/-- Extending an environment cannot change a sibling's ordered annotated constructor types. -/
theorem InstalledCtors.agree {before after : List Row} (sub : ∀ r ∈ before, r ∈ after)
    (nd : (after.map Row.name).Nodup) {np owner xs ys}
    (hx : InstalledCtors before np owner xs) (hy : InstalledCtors after np owner ys) : xs = ys := by
  obtain ⟨r, hr, hname, _, _, _, _, _, _, _, _, _, _, _, _, hk, hxs⟩ := hx
  obtain ⟨s, hs, hname', _, _, _, _, _, _, _, _, _, _, _, _, hk', hys⟩ := hy
  have eq := List.inj_on_of_nodup_map nd (sub r hr) hs
    (SessionHead.name.inj (hname.symm.trans hname'))
  subst s
  cases hk.symm.trans hk'
  refine paired_unique ?_ hxs hys
  rintro cn x y ⟨a, ha, na, _, tx, _⟩ ⟨b, hb, nb, _, ty, _⟩
  have eq := List.inj_on_of_nodup_map nd (sub a ha) hb (na.trans nb.symm)
  subst b
  exact Option.some.inj (tx.symm.trans ty)

/-- Peeling the installed roots fixes the seeds before erasure. -/
theorem InstalledInputs.seeds_agree {prior prior' roots roots' : List Row}
    (sub : ∀ r ∈ roots, r ∈ roots') (nd : (roots'.map Row.name).Nodup)
    {primary np cat cat' xs ys}
    (hx : InstalledInputs prior roots primary np cat xs)
    (hy : InstalledInputs prior' roots' primary np cat' ys) : xs = ys := by
  refine paired_unique ?_ hx.1 hy.1
  rintro owner x y ⟨ts, ht, h⟩ ⟨us, hu, h'⟩
  obtain rfl := ht.agree sub nd hu
  exact Option.some.inj (h.symm.trans h')

/-- Agreement on an erased positive lookup lifts to every labelled sibling constructor. -/
theorem InstalledInputs.lookup_agree {prior prior' roots roots' : List Row}
    (sub : ∀ r ∈ prior, r ∈ prior') (nd : (prior'.map Row.name).Nodup)
    {primary primary' np np' cat cat' xs ys}
    (hx : InstalledInputs prior roots primary np cat xs)
    (hy : InstalledInputs prior' roots' primary' np' cat' ys)
    {hd : SessionHead}
    (eq : Leap.SessionTheory.Nested.eraseCatalogue cat hd =
      Leap.SessionTheory.Nested.eraseCatalogue cat' hd) : cat hd = cat' hd := by
  unfold Leap.SessionTheory.Nested.eraseCatalogue at eq
  cases h : cat hd <;> cases h' : cat' hd <;> simp only [h, h', Option.map_none, Option.map_some,
    reduceCtorEq, Option.some.injEq] at eq ⊢
  · have a := hx.2 _ _ h
    have b := hy.2 _ _ h'
    rename_i c d
    cases c
    cases d
    simp only [Leap.SessionTheory.Nested.Container.erase, Leap.SessionTheory.ContainerAt.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := eq
    have e := paired_unique (R := fun n => InstalledCtors prior _ (.name n))
      (S := fun n => InstalledCtors prior' _ (.name n)) (fun _ _ _ => InstalledCtors.agree sub nd) a b
    cases e
    rfl

open Leap.SessionTheory.Nested in
/-- Catalogue agreement at the visited heads suffices even if later rows add other entries.
Replay reproduces each selected occurrence, including repeated uses of an existing key. -/
theorem InstalledInputs.replay {prior roots after : List Row}
    (sub : ∀ r ∈ prior, r ∈ after) (installed : ∀ r ∈ roots, r ∈ after)
    (nd : (after.map Row.name).Nodup) {primary np cat cat' xs ys levels outs outs' reg reg'}
    (hx : InstalledInputs prior roots primary np cat xs)
    (hy : InstalledInputs after after primary np cat' ys)
    (coh : Coherent cat)
    (run : SessionQueue cat primary np levels List.nil xs outs reg)
    (again : SessionQueue cat' primary np levels List.nil ys outs' reg')
    (seeds : ∀ cs ∈ xs, ∀ c ∈ cs, ∀ hd, c.Occurs (· = hd) →
      eraseCatalogue cat hd = eraseCatalogue cat' hd)
    (added : ∀ e ∈ reg, ∀ c ∈ e.bodies, ∀ hd, c.Occurs (· = hd) →
      eraseCatalogue cat hd = eraseCatalogue cat' hd) :
    outs = outs' ∧ reg = reg' := by
  obtain rfl := hx.seeds_agree installed nd hy
  exact run.agree again coh .nil
    (fun cs hcs c hc hd h => hx.lookup_agree sub nd hy (seeds cs hcs c hc hd h))
    (fun e he c hc hd h => hx.lookup_agree sub nd hy (added e he c hc hd h))

/-- Field walk from a written field domain to its ordinary or recursive exit. -/
inductive FieldWalkT (rows₀ : List Row) (Avoid Indep : OpenTerm → Prop)
    (unary binary : List Name) : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FieldWalkT rows₀ Avoid Indep unary binary x List.nil x
  | expose {x y bs z} : ExposeStepT rows₀ x y →
      FieldWalkT rows₀ Avoid Indep unary binary y bs z →
      FieldWalkT rows₀ Avoid Indep unary binary x bs z
  | peel {A A' B i bs z} : UnannotatesT unary binary A A' →
      Avoid A' → Indep A' →
      FieldWalkT rows₀ Avoid Indep unary binary (B.substOne (.free i) 0) bs z →
      FieldWalkT rows₀ Avoid Indep unary binary (.pi A B) ((i, A') :: bs) z

/-- All free locals occurring in `e` lie in `xs`. -/
def ScopedT (xs : List Nat) : OpenTerm → Prop
  | .free y => y ∈ xs
  | .app f a => ScopedT xs f ∧ ScopedT xs a
  | .lam t b | .pi t b => ScopedT xs t ∧ ScopedT xs b
  | .letE t v b _ => ScopedT xs t ∧ ScopedT xs v ∧ ScopedT xs b
  | .proj _ _ s => ScopedT xs s
  | _ => True

def BinderScopeT (xs : List Nat) : List OpenBinderT → Prop
  | [] => True
  | (i, dom) :: bs => ScopedT xs dom ∧ BinderScopeT (xs ++ [i]) bs

def ExitAtT (b : BlockDecl) (reg : Registry) (levels : List ULevel) (P : List OpenBinderT)
    (arity : Nat → Nat) (Clean : OpenTerm → Prop) :
    FieldExitT b.types.length reg.length → OpenTerm → Prop
  | .ordinary, z => Clean z
  | .recursive t indices, z =>
      let tn := match t with | .inl s => s.val | .inr a => b.types.length + a.val
      ∃ hd, memberHeadT b reg tn = some hd ∧
        z.spine = (.const hd levels, OpenTermH.vars P ++ indices) ∧
        indices.length = arity tn ∧ ∀ i ∈ indices, Clean i

def recIdsBeforeT {p r : Nat} (fields : List OpenBinderT) (exits : Fin fields.length → FieldExitT p r)
    (g : Nat) : List Nat :=
  (List.finRange fields.length).filterMap fun i =>
    if i.val < g then
      match exits i with
      | .recursive _ _ => some (fields[i]).1
      | .ordinary => none
    else none

def OpenedCtorT (unary binary : List Name) (root : OpenTerm) (P params : List OpenBinderT)
    (fields : List OpenBinderT) (unannotated : List OpenTerm) (ret : OpenTerm) : Prop :=
  params.map Prod.fst = P.map Prod.fst ∧
  root = OpenTermH.bindRaw false params (OpenTermH.bindRaw false fields ret) ∧
  unannotated.length = fields.length ∧
  (∀ (g : Fin fields.length) (hu : g.val < unannotated.length),
    UnannotatesT unary binary (fields[g]).2 unannotated[g.val]) ∧
  (P.map Prod.fst ++ fields.map Prod.fst).Nodup ∧
  (∀ p ∈ params, p.2.ClosedAt 0) ∧ (∀ f ∈ fields, f.2.ClosedAt 0) ∧ ret.ClosedAt 0

def FieldWalkAtT (rows₀ : List Row) (unary binary : List Name) (b : BlockDecl) (reg : Registry)
    (levels : List ULevel) (P : List OpenBinderT) (arity : Nat → Nat)
    (earlier recIds : List Nat) (dom : OpenTerm) (args : List OpenBinderT)
    (z : OpenTerm) (exit : FieldExitT b.types.length reg.length) : Prop :=
  let active : List SessionHead :=
    (b.types.map fun t => SessionHead.name t.sig.name) ++
    List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)
  let Avoid := fun x : OpenTerm => OpenTerm.mentions active x = false
  let Indep := fun x : OpenTerm => ∀ y ∈ recIds, x.freeIn y = false
  FieldWalkT rows₀ Avoid Indep unary binary dom args z ∧
  ExitAtT b reg levels P arity (fun x => Avoid x ∧ Indep x) exit z ∧
  (P.map Prod.fst ++ earlier ++ args.map Prod.fst).Nodup ∧
  BinderScopeT (P.map Prod.fst ++ earlier) args

/-! ### Three syntactic support checks (N2, N7a, N7b/N8) -/

def Term.apps (f : Term) (xs : List Term) : Term := xs.foldl .app f

inductive Term.UniformOccs (primaryNames : List Name) (ps : List Name) (np : Nat) :
    Nat → Term → Prop where
  | occ {d n} : n ∈ primaryNames →
      UniformOccs primaryNames ps np d
        (Term.apps (.const n (ps.map ULevel.param))
          (List.ofFn fun q : Fin np => Term.bound (d + (np - 1 - q.val))))
  | const {d n us} : n ∉ primaryNames → UniformOccs primaryNames ps np d (.const n us)
  | app {d f a} : UniformOccs primaryNames ps np d f → UniformOccs primaryNames ps np d a →
      UniformOccs primaryNames ps np d (.app f a)
  | lam {d t b} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np (d + 1) b →
      UniformOccs primaryNames ps np d (.lam t b)
  | pi {d t b} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np (d + 1) b →
      UniformOccs primaryNames ps np d (.pi t b)
  | letE {d t v b nd} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np d v →
      UniformOccs primaryNames ps np (d + 1) b → UniformOccs primaryNames ps np d (.letE t v b nd)
  | proj {d o i s} : o ∉ primaryNames → UniformOccs primaryNames ps np d s →
      UniformOccs primaryNames ps np d (.proj o i s)
  | bound {d i} : UniformOccs primaryNames ps np d (.bound i)
  | free {d x} : UniformOccs primaryNames ps np d (.free x)
  | sort {d l} : UniformOccs primaryNames ps np d (.sort l)
  | natLit {d k} : (∀ n ∈ natLiteralNames, n ∉ primaryNames) → UniformOccs primaryNames ps np d (.natLit k)
  | strLit {d s} : (∀ n ∈ stringLiteralNames, n ∉ primaryNames) → UniformOccs primaryNames ps np d (.strLit s)
  | byteArrayLit {d s} : (∀ n ∈ byteArrayLiteralNames, n ∉ primaryNames) → UniformOccs primaryNames ps np d (.byteArrayLit s)

def UniformOccsOK (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  let primaryNames := b.types.map (·.sig.name)
  ∀ (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length),
    ∃ body : Term,
      (OpenTerm.toClosedDExpr ((b.types[s]).ctors[c]).sig.type.toOpen).bind (DExpr.peelPis b.params) =
        OpenTerm.toClosedDExpr body.toOpen ∧
      body.UniformOccs primaryNames syn.universes b.params 0

structure GroupPartition (rows₀ : List Row) (reg : Registry) (keys : FullKeys reg) where
  ngroups : Nat
  groupOf : Fin reg.length → Fin ngroups
  groupNested : Fin ngroups → Nat
  groupSibs : Fin ngroups → List Name
  groupLevels : Fin ngroups → List RawUniv
  groupParams : Fin ngroups → List (DExpr SessionHead)
  fullParams : Fin ngroups → List (Leap.SessionTheory.Nested.Tree SessionHead)
  projects : ∀ a : Fin reg.length, (keys a).erase = reg[a].key
  unique : ∀ a b, keys a = keys b → a = b
  paramsAt : ∀ a : Fin reg.length, (keys a).params = fullParams (groupOf a)
  paramsErase : ∀ g, groupParams g = (fullParams g).map Leap.SessionTheory.Nested.Tree.erase
  entriesOK : ∀ a : Fin reg.length,
    let g := groupOf a
    ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ np ni cs rec res idx imp isK hasProj hasEta large,
        r.kind = .former np ni cs rec (groupNested g) (groupSibs g) res idx imp isK hasProj hasEta large ∧
        reg[a].key.rawLevels = groupLevels g ∧
        reg[a].key.abstractedParams = groupParams g
  /-- An entry's container is the sibling at its own sort. -/
  occ : ∀ a : Fin reg.length,
    (groupSibs (groupOf a))[reg[a].key.containerSort]? = some reg[a].key.containerOcc
  /-- Entries with one container block, one level list and one annotated parameter list are one group. -/
  whole : ∀ a₁ a₂ : Fin reg.length,
    groupSibs (groupOf a₁) = groupSibs (groupOf a₂) →
    reg[a₁].key.rawLevels = reg[a₂].key.rawLevels →
    (keys a₁).params = (keys a₂).params →
    groupOf a₁ = groupOf a₂
  /-- A group has an entry for every sibling of its container. -/
  complete : ∀ (g : Fin ngroups) (s : Fin (groupSibs g).length),
    ∃ a : Fin reg.length, groupOf a = g ∧ reg[a].key.containerSort = s.val

/-- A group's ordinal is determined by the full parameter vector and the sibling sort. -/
theorem GroupPartition.key_at {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) (a : Fin reg.length) :
    keys a = ⟨reg[a].key.containerOcc, reg[a].key.containerSort,
      gp.groupLevels (gp.groupOf a), gp.fullParams (gp.groupOf a)⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := gp.entriesOK a
  rw [← hl, ← gp.projects a, ← gp.paramsAt a]
  rfl

theorem GroupPartition.same_slot {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) {a b : Fin reg.length}
    (group : gp.groupOf a = gp.groupOf b) (sort : reg[a].key.containerSort = reg[b].key.containerSort) :
    a = b := by
  have ha := gp.occ a
  rw [group, sort, gp.occ b] at ha
  apply gp.unique
  rw [gp.key_at a, gp.key_at b, group, sort, Option.some.inj ha]

/-- Match a field to a sibling using the complete parameter trees. -/
theorem GroupPartition.same_key {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) {a b : Fin reg.length}
    (occ : reg[a].key.containerOcc = reg[b].key.containerOcc)
    (sort : reg[a].key.containerSort = reg[b].key.containerSort)
    (levels : (keys a).levels = (keys b).levels)
    (params : (keys a).params = (keys b).params) : a = b := by
  rw [← gp.projects a, ← gp.projects b] at occ sort
  apply gp.unique
  revert occ sort levels params
  cases keys a
  cases keys b
  simp only [Leap.SessionTheory.Nested.Key.erase, Leap.SessionTheory.Nested.Key.mk.injEq]
  exact fun ho hs hl hp => ⟨ho, hs, hl, hp⟩

/-- A field and its family map specialize the same installed template. Only the resulting
key must determine a unique position. Distinct templates can specialize to one key. -/
theorem GroupPartition.same_specialization {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) {a b i j : Fin reg.length}
    {us : List Name} {template : Leap.SessionTheory.Nested.Key SessionHead Name}
    (group : gp.groupOf a = gp.groupOf b)
    (field : template.specialize us (keys a).levels (keys a).params = some (keys i))
    (family : template.specialize us (keys b).levels (keys b).params = some (keys j)) :
    i = j := by
  have levels : (keys a).levels = (keys b).levels := by rw [gp.key_at a, gp.key_at b, group]
  have params : (keys a).params = (keys b).params := by rw [gp.paramsAt, gp.paramsAt, group]
  rw [levels, params] at field
  exact gp.unique i j (Option.some.inj (field.symm.trans family))

/-- Replaying the template fixes the lookup at each installation ordinal. -/
theorem GroupPartition.replay_specialization {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) {a dst : Fin reg.length} {us : List Name}
    {template installed : Leap.SessionTheory.Nested.Key SessionHead Name}
    (replay : template = installed)
    (family : template.specialize us (gp.groupLevels (gp.groupOf a)) (gp.fullParams (gp.groupOf a)) =
      some (keys dst)) :
    installed.specialize us (keys a).levels (keys a).params = some (keys dst) := by
  rw [← replay, gp.key_at a]
  exact family

/-- Cast through the installing signature by ordinal, including when two distinct
templates have a common specialization. -/
theorem GroupPartition.installed_position {rows : List Row} {reg : Registry} {keys : FullKeys reg}
    (gp : GroupPartition rows reg keys) {a b i j : Fin reg.length}
    {us : List Name} {installed : Registry} {templates : FullKeys installed}
    {x y : Fin installed.length}
    (group : gp.groupOf a = gp.groupOf b) (ordinal : x.val = y.val)
    (field : (templates x).specialize us (keys a).levels (keys a).params = some (keys i))
    (family : (templates y).specialize us (keys b).levels (keys b).params = some (keys j)) :
    i = j := by
  obtain rfl := Fin.ext ordinal
  exact gp.same_specialization group field family

/-- Auxiliary `a'` occurs anywhere in the expanded constructors of entry `a`. -/
def MentionsPriv (outss : List (List (DExpr SessionHead))) (p a a' : Nat) : Prop :=
  ∃ ct ∈ outss[p + a]?.getD [], ct.Mentions (fun hd => hd = .priv a') (fun _ _ => False)

/-- Existing `group_order` + `has_own_prefix = false` (N7a). -/
def GroupOrderOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  ∃ (gp : GroupPartition rows₀ syn.registry syn.fullKeys) (pos : Fin gp.ngroups → Nat),
    (∀ g : Fin gp.ngroups, gp.groupNested g = 0 →
      ∀ param ∈ gp.groupParams g,
        match param.spine with
        | (.const (.name sib) _, pfx) =>
            sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
            pfx ≠ (gp.groupParams g).take pfx.length
        | _ => True) ∧
    (∀ (a₁ a₂ : Fin syn.registry.length),
      gp.groupNested (gp.groupOf a₁) = 0 → gp.groupNested (gp.groupOf a₂) = 0 →
      gp.groupOf a₁ ≠ gp.groupOf a₂ →
      MentionsPriv syn.outss b.types.length a₁.val a₂.val →
      pos (gp.groupOf a₂) < pos (gp.groupOf a₁))

/-- Peel leading Π binders syntactically and take the head constant of the spine (R3). -/
def DExpr.peeledHead : DExpr SessionHead → Option SessionHead
  | .pi _ b => peeledHead b
  | e => match e.spine.1 with
    | .const hd _ => some hd
    | _ => none

/-- `target` occurs in `e` outside the single R3-matched peeled head `matchedHead`. -/
def DExpr.MentionsOutsidePeeledHead (matchedHead : Option SessionHead) (target : SessionHead) :
    DExpr SessionHead → Prop
  | .pi d b =>
      d.Mentions (fun hd => hd = target) (fun _ _ => False) ∨
      MentionsOutsidePeeledHead matchedHead target b
  | e =>
      let (hd, args) := e.spine
      (match hd with
       | .const h _ => if matchedHead = some h then False else h = target
       | _ => hd.Mentions (fun h => h = target) (fun _ _ => False)) ∨
      ∃ a ∈ args, a.Mentions (fun h => h = target) (fun _ _ => False)

/-- Confined zero check R1–R4 (N7b, N8) with direct row-lookup trigger. Equivalent to
`ZeroCheckNestedOK` under `(rows₀.map (·.name)).Nodup` and `GroupOrderOK`. -/
def ZeroCheckNestedOKTrig (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  (syn.registry ≠ [] ∧ (∃ φ, syn.resultLevel.eval φ = 0) ∧
    ∃ a : Fin syn.registry.length, ∃ r ∈ rows₀, r.name = syn.registry[a].key.containerOcc ∧
      ∃ np ni cs rec nst all res idx imp isK hasProj hasEta large,
        r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large ∧ nst > 0) →
  ∃ (gp : GroupPartition rows₀ syn.registry syn.fullKeys) (pos : Fin gp.ngroups → Nat),
    ∀ g : Fin gp.ngroups,
      ∃ (tContainers : List (Name × ContainerAt SessionHead Name))
        (tSeeds tOutss : List (List (DExpr SessionHead)))
        (tReg : Registry) (tParams : Nat) (tLevels : List Name),
        ∃ hlen : tSeeds.length = (gp.groupSibs g).length,
        (∀ s : Fin (gp.groupSibs g).length,
          ∃ rf ∈ rows₀, rf.name = (gp.groupSibs g)[s] ∧ rf.params = tLevels ∧
            rf.unsafeFlag = false ∧ rf.partialFlag = false ∧
            ∃ ni cs rec res idx imp isK hasProj hasEta large,
              rf.kind = .former tParams ni cs rec (gp.groupNested g) (gp.groupSibs g) res idx imp isK hasProj hasEta large ∧
              List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
                ∃ rc ∈ rows₀, rc.name = cn ∧ rc.params = tLevels ∧
                  rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
                  ∃ nf, rc.kind = .ctor (gp.groupSibs g)[s] tParams nf ∧
                  (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
                cs (tSeeds[s.val]'(by omega))) ∧
        ContainerCatalogueT rows₀ (gp.groupSibs g) tContainers tSeeds ∧
        ∃ (tKeys : FullKeys tReg),
          (if gp.groupNested g = 0 then tReg = [] ∧ tOutss = tSeeds
           else Leap.SessionTheory.Nested.KeyedDiscovery
             (InstalledInputs rows₀ rows₀ ((gp.groupSibs g).map .name) tParams)
             ⟨(gp.groupSibs g).map .name,
               (fun | .name n => (tContainers.find? (·.1 == n)).map Prod.snd | .priv _ => none),
               tSeeds, tReg, tOutss⟩ tParams (tLevels.map .param) tKeys) ∧
          ∃ (famAux : Fin tReg.length → Fin syn.registry.length),
          (∀ τ : Fin tReg.length,
            (tKeys τ).specialize tLevels (gp.groupLevels g) (gp.fullParams g) =
              some (syn.fullKeys (famAux τ))) ∧
          ∀ (mem : Fin (gp.groupSibs g).length ⊕ Fin tReg.length)
            (e : Fin syn.registry.length),
            (match mem with
             | .inl s => gp.groupOf e = g ∧ syn.registry[e].key.containerSort = s.val
             | .inr τ => e = famAux τ) →
            let tIdx := match mem with | .inl s => s.val | .inr τ => (gp.groupSibs g).length + τ.val
            ∀ (c : Nat) (tCt bCt : DExpr SessionHead),
              (tOutss[tIdx]?.bind (·[c]?)) = some tCt →
              (syn.outss[b.types.length + e.val]?.bind (·[c]?)) = some bCt →
              ∀ (k : Nat) (tDom bDom : DExpr SessionHead),
                DExpr.piDomainAt tCt k = some tDom → DExpr.piDomainAt bCt k = some bDom →
                let matchedHead : Option SessionHead :=
                  match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
                  | some (.name sib), some (.priv a') =>
                      if ∃ (ha' : a' < syn.registry.length),
                          gp.groupOf ⟨a', ha'⟩ = g ∧
                          (gp.groupSibs g)[(syn.registry[a']).key.containerSort]? = some sib
                      then some (.priv a') else none
                  | some (.priv τ), some (.priv a') =>
                      if ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = a'
                      then some (.priv a') else none
                  | _, _ => none
                ∀ a' : Fin syn.registry.length,
                  DExpr.MentionsOutsidePeeledHead matchedHead (.priv a'.val) bDom →
                  pos (gp.groupOf a') < pos g

/-- Confined zero check R1–R4 (N7b, N8), strictly positive in `rows₀` by reading nested
counts from the group partition `gp`. -/
def ZeroCheckNestedOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  ∃ (gp : GroupPartition rows₀ syn.registry syn.fullKeys) (pos : Fin gp.ngroups → Nat),
    (syn.registry ≠ [] ∧ (∃ φ, syn.resultLevel.eval φ = 0) ∧ ∃ g, gp.groupNested g > 0) →
    ∀ g : Fin gp.ngroups,
      ∃ (tContainers : List (Name × ContainerAt SessionHead Name))
        (tSeeds tOutss : List (List (DExpr SessionHead)))
        (tReg : Registry) (tParams : Nat) (tLevels : List Name),
        ∃ hlen : tSeeds.length = (gp.groupSibs g).length,
        (∀ s : Fin (gp.groupSibs g).length,
          ∃ rf ∈ rows₀, rf.name = (gp.groupSibs g)[s] ∧ rf.params = tLevels ∧
            rf.unsafeFlag = false ∧ rf.partialFlag = false ∧
            ∃ ni cs rec res idx imp isK hasProj hasEta large,
              rf.kind = .former tParams ni cs rec (gp.groupNested g) (gp.groupSibs g) res idx imp isK hasProj hasEta large ∧
              List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
                ∃ rc ∈ rows₀, rc.name = cn ∧ rc.params = tLevels ∧
                  rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
                  ∃ nf, rc.kind = .ctor (gp.groupSibs g)[s] tParams nf ∧
                  (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
                cs (tSeeds[s.val]'(by omega))) ∧
        ContainerCatalogueT rows₀ (gp.groupSibs g) tContainers tSeeds ∧
        ∃ (tKeys : FullKeys tReg),
          (if gp.groupNested g = 0 then tReg = [] ∧ tOutss = tSeeds
           else Leap.SessionTheory.Nested.KeyedDiscovery
             (InstalledInputs rows₀ rows₀ ((gp.groupSibs g).map .name) tParams)
             ⟨(gp.groupSibs g).map .name,
               (fun | .name n => (tContainers.find? (·.1 == n)).map Prod.snd | .priv _ => none),
               tSeeds, tReg, tOutss⟩ tParams (tLevels.map .param) tKeys) ∧
          ∃ (famAux : Fin tReg.length → Fin syn.registry.length),
          (∀ τ : Fin tReg.length,
            (tKeys τ).specialize tLevels (gp.groupLevels g) (gp.fullParams g) =
              some (syn.fullKeys (famAux τ))) ∧
          ∀ (mem : Fin (gp.groupSibs g).length ⊕ Fin tReg.length)
            (e : Fin syn.registry.length),
            (match mem with
             | .inl s => gp.groupOf e = g ∧ syn.registry[e].key.containerSort = s.val
             | .inr τ => e = famAux τ) →
            let tIdx := match mem with | .inl s => s.val | .inr τ => (gp.groupSibs g).length + τ.val
            ∀ (c : Nat) (tCt bCt : DExpr SessionHead),
              (tOutss[tIdx]?.bind (·[c]?)) = some tCt →
              (syn.outss[b.types.length + e.val]?.bind (·[c]?)) = some bCt →
              ∀ (k : Nat) (tDom bDom : DExpr SessionHead),
                DExpr.piDomainAt tCt k = some tDom → DExpr.piDomainAt bCt k = some bDom →
                let matchedHead : Option SessionHead :=
                  match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
                  | some (.name sib), some (.priv a') =>
                      if ∃ (ha' : a' < syn.registry.length),
                          gp.groupOf ⟨a', ha'⟩ = g ∧
                          (gp.groupSibs g)[(syn.registry[a']).key.containerSort]? = some sib
                      then some (.priv a') else none
                  | some (.priv τ), some (.priv a') =>
                      if ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = a'
                      then some (.priv a') else none
                  | _, _ => none
                ∀ a' : Fin syn.registry.length,
                  DExpr.MentionsOutsidePeeledHead matchedHead (.priv a'.val) bDom →
                  pos (gp.groupOf a') < pos g

/-! ### `BlockLayoutPos`, `BlockUnsafeLayout`, and `BlockRows` -/

/-- Strictly positive syntactic layout of a safe inductive block, parameterized by `syn : BlockSyn b`. -/
def BlockLayoutPos (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) (rs : List Row) : Prop :=
  b.types ≠ [] ∧
  (∀ i ∈ b.types, i.unsafeFlag = false ∧ i.sig.params = syn.universes ∧
    ∀ c ∈ i.ctors, c.unsafeFlag = false ∧ c.sig.params = syn.universes) ∧
  syn.universes.Nodup ∧
  (if syn.onlyProp then syn.recUniverses = syn.universes ∧ syn.elim = .zero
   else ∃ u, syn.recUniverses = u :: syn.universes ∧ u ∉ syn.universes ∧ syn.elim = .param u) ∧
  syn.indexLevels.length = b.types.length ∧
  (syn.recursive = false → syn.registry = [] ∧ ∀ j c g, syn.exits j c g = .ordinary) ∧
  ((syn.kFlag = true → memberCountT b syn.registry = 1 ∧
    (∀ φ, syn.resultLevel.eval φ = 0) ∧
    ∃ j c, ctorsOfT syn.outss j.val = 1 ∧ syn.fields j c = []) ∧
    ∀ i ∈ b.types, i.isImpredicative = syn.isImpredicative ∧
      i.isK = syn.kFlag ∧ i.hasLargeElim = !syn.onlyProp ∧
      (i.hasProjections = true → syn.isImpredicative = false ∧ i.ctors.length = 1 ∧ i.indices = 0) ∧
      (i.hasEta = true → i.hasProjections = true ∧ syn.isImpredicative = false ∧
        i.ctors.length = 1 ∧ i.indices = 0 ∧ syn.registry = [] ∧
        ∀ j c g, syn.exits j c g = .ordinary)) ∧
  (rs.map (·.name)).Nodup ∧
  (∀ r ∈ rs, r.unsafeFlag = false ∧ r.partialFlag = false) ∧
  rs.length = b.types.length + totalCtorsT b + memberCountT b syn.registry ∧
  (∀ s : Fin b.types.length,
    ∃ r, rs[s.val]? = some r ∧ SigEq (b.types[s]).sig r ∧
      ∃ idxL, syn.indexLevels[s.val]? = some idxL ∧
      r.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
        syn.recursive syn.registry.length (b.types.map (·.sig.name))
        syn.resultLevel idxL syn.isImpredicative syn.kFlag
        (b.types[s]).hasProjections (b.types[s]).hasEta (!syn.onlyProp)) ∧
  (List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
      SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
    (b.types.flatMap fun i => i.ctors.map (i, ·))
    ((rs.drop b.types.length).take (totalCtorsT b))) ∧
  GadgetsOK rows₀ syn.unaryGadgets syn.binaryGadgets ∧
  ContainerCatalogueT rows₀ (b.types.map (·.sig.name)) syn.containers syn.seeds ∧
  List.Forall₂ (fun (i : IndDecl) (ss : List (DExpr SessionHead)) =>
    List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
      (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
      i.ctors ss) b.types syn.seeds ∧
  Leap.SessionTheory.Nested.KeyedDiscovery
    (InstalledInputs rows₀ rs ((b.types.map (·.sig.name)).map .name) b.params)
    ⟨(b.types.map (·.sig.name)).map .name, syn.containerFn, syn.seeds, syn.registry, syn.outss⟩
    b.params (syn.universes.map RawUniv.param) syn.fullKeys ∧
  syn.outss.length = memberCountT b syn.registry ∧
  (∀ s : Fin b.types.length,
    syn.arity s.val = (b.types[s]).indices ∧
    syn.former (Fin.castAdd syn.registry.length s) = (b.types[s]).sig.type.toOpen ∧
    (b.types[s]).sig.type.toOpen.ClosedAt 0) ∧
  (∀ a : Fin syn.registry.length,
    ∃ r ∈ rows₀, r.name = syn.registry[a].key.containerOcc ∧
      ∃ np ni cs rec nst all res idx imp isK hasProj hasEta large,
        r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large ∧
        syn.arity (b.types.length + a.val) = ni ∧
        ∃ (fDExpr rDExpr peeled copied : DExpr SessionHead),
          OpenTerm.toClosedDExpr (syn.former (Fin.natAdd b.types.length a)) = some fDExpr ∧
          OpenTerm.toClosedDExpr r.type.toOpen = some rDExpr ∧
          DExpr.peelPis np rDExpr = some peeled ∧
          DExpr.copyLevels r.params syn.registry[a].key.rawLevels peeled = some copied ∧
          DExpr.peelPis b.params fDExpr =
            some (DExpr.instTerms syn.registry[a].key.abstractedParams 0 copied)) ∧
  (∀ s c, syn.pubRoot s c = ((b.types[s]).ctors[c]).sig.type) ∧
  (∀ j c,
    (syn.registry = [] →
      ((b.types[j.val]?).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen) =
        some (syn.expandedRoot j c)) ∧
    (syn.registry ≠ [] → ∃ r body,
      OpenTerm.toClosedDExpr (syn.expandedRoot j c) = some r ∧
      DExpr.peelPis b.params r = some body ∧
      (syn.outss[j.val]?).bind (·[c.val]?) = some body)) ∧
  syn.P.length = b.params ∧ (syn.P.map Prod.fst).Nodup ∧
  (∀ s c, (syn.pubParams s c).map Prod.fst = syn.P.map Prod.fst ∧
    (syn.pubRoot s c).toOpen =
      OpenTermH.bindRaw false (syn.pubParams s c) (OpenTermH.bindRaw false (syn.pubFields s c) (syn.pubRet s c)) ∧
    ((b.types[s]).ctors[c]).fields = (syn.pubFields s c).length ∧
    (syn.P.map Prod.fst ++ (syn.pubFields s c).map Prod.fst).Nodup ∧
    (∀ p ∈ syn.pubParams s c, p.2.ClosedAt 0) ∧
    (∀ f ∈ syn.pubFields s c, f.2.ClosedAt 0) ∧
    (syn.pubRet s c).ClosedAt 0 ∧
    ∃ hd us, (syn.pubRet s c).spine.1 = .const hd us) ∧
  (∀ j c, OpenedCtorT syn.unaryGadgets syn.binaryGadgets (syn.expandedRoot j c)
    syn.P (syn.ctorParams j c) (syn.fields j c) (syn.unannotated j c) (syn.ret j c)) ∧
  (∀ j c g,
    FieldWalkAtT rows₀ syn.unaryGadgets syn.binaryGadgets b syn.registry
      (syn.universes.map ULevel.param) syn.P syn.arity
      (((syn.fields j c).take g.val).map Prod.fst)
      (recIdsBeforeT (syn.fields j c) (syn.exits j c) g.val)
      ((syn.fields j c)[g]).2 (syn.args j c g) (syn.tails j c g) (syn.exits j c g)) ∧
  (∀ j c,
    let active : List SessionHead :=
      (b.types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn (fun a : Fin syn.registry.length => SessionHead.priv a.val)
    ∃ hd idx, memberHeadT b syn.registry j.val = some hd ∧
      (syn.ret j c).spine = (.const hd (syn.universes.map ULevel.param), OpenTermH.vars syn.P ++ idx) ∧
      idx.length = syn.arity j.val ∧
      ∀ i ∈ idx, OpenTerm.mentions active i = false ∧
        ∀ y ∈ recIdsBeforeT (syn.fields j c) (syn.exits j c) (syn.fields j c).length,
          i.freeIn y = false) ∧
  GenRestoreOK rows₀ b syn rs ∧
  UniformOccsOK b syn ∧
  GroupOrderOK rows₀ b syn ∧
  ZeroCheckNestedOK rows₀ b syn

/-- Binders around a body, outermost first. -/
def Term.lams (doms : List Term) (body : Term) : Term := doms.foldr .lam body

/-- The `m` outermost binders of a rule body under `total` binders, read from under `lift` more
binders, outermost first. -/
def outerVars (lift total m : Nat) : List Term :=
  (List.range m).map fun i => Term.bound (total - 1 - i + lift)

/-- An induction hypothesis (`inductive.rs:1934-1942`): binders `xs` around a recursor row of the block
applied to the rule's own parameters, motives and minors, to that recursor's indices, and to a field
applied to `xs`. The target recursor shares the parameter, motive and minor counts, and its index count
is the number of index arguments, so the field application is at its major slot. Direct recursion has
no binder. Binder domains and index expressions are unconstrained. -/
def IHShaped (rs : List Row) (np nm nmin nfields : Nat) (t : Term) : Prop :=
  ∃ (xdoms : List Term) (target : Row) (us : List ULevel) (indices : List Term) (field : Nat),
    target ∈ rs ∧
    (∃ rules k ind, target.kind = .recursor np indices.length nm nmin rules k ind) ∧
    field < nfields ∧
    t = Term.lams xdoms ((Term.const target.name us).apps
      (outerVars xdoms.length (np + nm + nmin + nfields) (np + nm + nmin) ++ indices ++
        [(Term.bound (field + xdoms.length)).apps ((List.range xdoms.length).reverse.map Term.bound)]))

/-- A generated or restored rule (`inductive.rs:1926-1955`, restored by `restore_binders`): under
binders for the parameters, motives, minors and fields (innermost last), one minor applied to field
variables and to induction hypotheses. The binder domains are unconstrained. -/
def RuleShaped (rs : List Row) (np nm nmin : Nat) (ru : Rule) : Prop :=
  ∃ doms body, doms.length = np + nm + nmin + ru.nfields ∧ ru.rhs = Term.lams doms body ∧
    ∃ (minor : Nat) (fields : List Nat) (ihs : List Term),
      ru.nfields ≤ minor ∧ minor < ru.nfields + nmin ∧ (∀ i ∈ fields, i < ru.nfields) ∧
      body = (Term.bound minor).apps ((fields.map Term.bound) ++ ihs) ∧
      ∀ ih ∈ ihs, IHShaped rs np nm nmin ru.nfields ih

/-- The rules of every recursor of an unsafe block have the generated shape; each induction
hypothesis targets a recursor row of the same block with the same parameter, motive and minor counts.
When the K flag is set (`kernel/src/inductive.rs:1283`), every rule has zero constructor fields. -/
def UnsafeRulesShaped (rs : List Row) : Prop :=
  ∀ r ∈ rs, ∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
    ∀ ru ∈ rules, RuleShaped rs np nm nmin ru ∧ (k = true → ru.nfields = 0)

/-- Unsafe block layout (zero lookups into `rows₀`). -/
def BlockUnsafeLayout (b : BlockDecl) (rs : List Row) : Prop :=
  ∃ (ps : List Name) (nst : Nat) (rec : Bool) (res : ULevel) (idxLs : List ULevel),
    b.types ≠ [] ∧ ps.Nodup ∧ idxLs.length = b.types.length ∧
    (∀ i ∈ b.types, i.unsafeFlag = true ∧ i.sig.params = ps ∧
      ∀ c ∈ i.ctors, c.unsafeFlag = true ∧ c.sig.params = ps) ∧
    (rs.map (·.name)).Nodup ∧
    (∀ r ∈ rs, r.unsafeFlag = true ∧ r.partialFlag = false) ∧
    rs.length = b.types.length + totalCtorsT b + (b.types.length + nst) ∧
    (∀ s : Fin b.types.length,
      ∃ r idxL, rs[s.val]? = some r ∧ idxLs[s.val]? = some idxL ∧ SigEq (b.types[s]).sig r ∧
        r.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
          rec nst (b.types.map (·.sig.name)) res idxL
          (b.types[s]).isImpredicative (b.types[s]).isK
          (b.types[s]).hasProjections (b.types[s]).hasEta (b.types[s]).hasLargeElim) ∧
    (List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
        SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
      (b.types.flatMap fun i => i.ctors.map (i, ·))
      ((rs.drop b.types.length).take (totalCtorsT b))) ∧
    (∀ s : Fin b.types.length,
      ∃ r, rs[b.types.length + totalCtorsT b + s.val]? = some r ∧
        r.name = .str (b.types[s]).sig.name "rec" ∧
        ∃ np ni nm nmin rules k, r.kind = .recursor np ni nm nmin rules k (b.types[s]).sig.name) ∧
    (∀ a : Fin nst,
      ∃ r b0, b.types[0]? = some b0 ∧
        rs[b.types.length + totalCtorsT b + b.types.length + a.val]? = some r ∧
        r.name = .str b0.sig.name s!"rec_{a.val + 1}" ∧
        ∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind) ∧
    UnsafeRulesShaped rs

/-- Full syntactic layout behind `Model.Step.RowsOf` for `.inductive`. -/
def BlockRows (rows₀ : List Row) (flagged : List Name) (b : BlockDecl) (rs : List Row) : Prop :=
  BlockFresh rows₀ flagged rs ∧
  (∀ r ∈ rs, ReservedOK rows₀ r) ∧
  if b.isUnsafe then
    BlockUnsafeLayout b rs
  else
    ∃ syn : BlockSyn b, BlockLayoutPos rows₀ b syn rs

end Model
