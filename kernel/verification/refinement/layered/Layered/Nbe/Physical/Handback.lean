import Layered.Nbe.Physical.InitEngine

/-! # The persistent store returned by a checker -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe.Physical

abbrev handback (s : nbe.Store) : nbe.Store :=
  { s with wide := none, support := { s.support with live := 0#usize } }

/-- A job drops the support index while keeping the frames and their origins. -/
theorem StoreInv.handback {W G s ev} (inv : StoreInv W G s ev) :
    StoreInv W G (handback s) ev :=
  inv.transport (hnat := inv.native) (hwide := fun _ h => nomatch h)
    (by cases inv.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl
    (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid

end Layered.Nbe.Physical
