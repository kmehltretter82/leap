import Lean
import Aeneas

open PendingTCSync

-- 1. `elabTerm` registering stuck typeclass mvars leaves them visible in `Term.State.pendingMVars`,
--    allowing `fillStepIndexNat` to fill `SI := Nat` and solve both `SIdx` and `HasValidN`.
/-- info: after_elab: tcCount=2 -/
#guard_msgs in
def checkElabPending := check_pending_after_elab% (needValid (α := Nat))

-- 2. `synthesizeSyntheticMVars (postpone := .yes)` preserves postponed typeclass mvars in `pendingMVars`.
/-- info: after_synth: before=2 after=2 inMap=true -/
#guard_msgs in
def checkSynthPending := check_pending_after_synth%

-- 3. `synthesizeSyntheticMVars (postpone := .yes)` inside `withSynthesize` does not leak outer
--    postponed typeclass mvars back into the inner `pendingMVars`.
/-- info: with_synth: outerBefore=2 innerAfter=0 outerAfter=2 -/
#guard_msgs in
def checkWithSynthIsolation := check_with_synth_isolation% (needValid (α := Nat))

-- 4. End-to-end Iris `HeapView.lean:650` pattern: nested parent projection `.toHom` on `RFunctor.map f g`
--    inside `mapO H ...` with `ScopedSI` filling `{SI := Nat}` from `(← get).pendingMVars`.
section HeapViewPattern
open scoped ScopedSI

theorem heapR_map_eq {K A B A' B' : Type} {H : Type → Type}
    {T : OFunctorPre (SI := Nat)}
    [MyMap H K] [OFE (SI := Nat) A] [OFE (SI := Nat) B]
    [OFE (SI := Nat) A'] [OFE (SI := Nat) B'] [RFunctor (SI := Nat) T]
    (f : OFEHom (SI := Nat) A' A) (g : OFEHom (SI := Nat) B B')
    (m : H (T A B)) :
    HeapR K (SI := Nat) (T A' B') H ((mapO H (RFunctor.map f g).toHom).f m) := by
  trivial

end HeapViewPattern
