import Layered.Check.StorePool
import Layered.Session.CoreCalls

/-! Native verdicts and value caches of untagged checking stores. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The selected image's native verdicts are justified independently of the
current store's verdicts. The worker discards the latter before a fresh pass. -/
def SeedOK (t : term.Terms) (ev : env.Environment) (s : nbe.Store) : Prop :=
  ∀ seed, s.seed = some seed → HolderOK t ev seed.1 seed.2

theorem SeedOK.of_eq {t ev} {s out : nbe.Store} (h : SeedOK t ev s) (eq : out.seed = s.seed) :
    SeedOK t ev out :=
  fun image hit => h image (eq.symm.trans hit)

theorem SeedOK.none {t ev} {s : nbe.Store} (eq : s.seed = none) : SeedOK t ev s :=
  fun _ hit => nomatch eq.symm.trans hit

/-- Selection installs an image seed even on a reused store. The pool invariant
concerns live values and verdicts, while the seed belongs to this batch. -/
def WorkerStoreOK (inp : parse.Input) (rows : U32 → Option env.Decl) (s : nbe.Store) : Prop :=
  StorePoolEntryOK inp rows s ∧ SeedOK inp.t inp.env s

theorem StoreInv.setSeed {W G s ev} (inv : StoreInv W G s ev) (seed) :
    StoreInv W G { s with seed := seed } ev :=
  inv.transport (hnat := inv.native) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid

theorem StorePoolEntryOK.seed {inp rows s} (pool : StorePoolEntryOK inp rows s)
    (image : alloc.sync.Arc (nbe.Known × NativeVerdicts))
    (receipts : HolderOK inp.t inp.env image.1 image.2) :
    WorkerStoreOK inp rows { s with seed := some image } := by
  refine ⟨?_, fun _ eq => ?_⟩
  · rcases pool with ⟨fresh, holder, values⟩ | ⟨tag, gen, dead, bound, holder, names, values⟩
    · refine .inl ⟨fresh, holder, fun W reader => ?_⟩
      obtain ⟨vs, inv⟩ := values W reader
      exact ⟨vs, StoreInv.setSeed inv _⟩
    · refine .inr ⟨tag, gen, dead, bound, holder, names, fun reader ctx eligible same => ?_⟩
      obtain ⟨eq, jobRows, G, agrees, known, envOK, inv, locals⟩ := values reader ctx eligible same
      exact ⟨eq, jobRows, G, agrees, known, envOK, StoreInv.setSeed inv _, locals⟩
  · cases Option.some.inj eq
    exact receipts

/-- A seeded store has default values in every reader. The cloned verdicts retain their
owner's key even at readers where that key would be cleared on selection. -/
theorem seed_pool_with_holder {t ev} {base copy : NativeVerdicts} {key : nbe.Known} {s : nbe.Store}
    (holder : HolderOK t ev key base)
    (clone : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal base = Result.ok copy)
    (seed : nbe.Store.with_verdicts key copy = Result.ok s) :
    s.generation = none ∧ HolderOK t ev s.verdict_known s.native ∧
      ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader := by
  obtain ⟨_, cloned, same, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl) base
  cases Result.ok_injective (cloned.symm.trans clone)
  unfold nbe.Store.with_verdicts at seed
  obtain ⟨fresh, hdef, seed⟩ := bind_eq_ok seed
  cases Result.ok_injective seed
  refine ⟨(store_default_spec hdef).2.2.2.1, fun ctx heads m hit => holder ctx heads m (same ▸ hit), ?_⟩
  intro W reader
  have inv := (store_default_inv (W := W) (env := reader) hdef).1
  refine ⟨fresh.native, inv.transport (hnat := inv.native) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid⟩

/-- Releasing values copies the supplied verdict map to the released store. -/
theorem release_values_with_native {s out : nbe.Store} (vs : NativeVerdicts)
    (run : nbe.Store.release_values s = Result.ok out) :
    nbe.Store.release_values { s with native := vs } = Result.ok { out with native := vs } := by
  unfold nbe.Store.release_values core.mem.take at run ⊢
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨_, takeNative, run⟩ := bind_eq_ok run
  obtain ⟨_, defaultNative, takeNative⟩ := bind_eq_ok takeNative
  cases Result.ok_injective takeNative
  obtain ⟨_, takeSigs, run⟩ := bind_eq_ok run
  obtain ⟨_, defaultSigs, takeSigs⟩ := bind_eq_ok takeSigs
  cases Result.ok_injective takeSigs
  obtain ⟨_, fresh, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  simp only [defaultNative, defaultSigs, fresh, bind_ok, Aeneas.Std.uncurry_apply_pair]

theorem release_pool_values {s out : nbe.Store}
    (values : ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader)
    (run : nbe.Store.release_values s = Result.ok out) :
    ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { out with native := vs } reader := by
  intro W reader
  obtain ⟨vs, inv⟩ := values W reader
  exact ⟨vs, (store_release_values_inv inv (release_values_with_native vs run)).1⟩

end Layered.Check
