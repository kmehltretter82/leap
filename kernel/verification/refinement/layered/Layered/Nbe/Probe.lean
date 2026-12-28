import LeapRefinement.Fixpoint

set_option autoImplicit false

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- After a pooled abort the probe always stops. Only the credit register can vary.
The balance calculation is pure and supplies no evidence for conversion. -/
theorem pooled_stop {α : Type} {spent : Bool} {region : Result Bool} {eligible : Prop}
    [Decidable eligible] {balance : Result U32} {keep out : α} {save : U32 → α}
    (run : (if spent = true then do
      let inside ← region
      if inside = true then ok keep
      else if eligible then do
        let n ← balance
        ok (save n)
      else ok keep
    else ok keep) = ok out) :
    out = keep ∨ ∃ n, out = save n := by
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · exact .inl (Result.ok_injective run).symm
    split at run
    · obtain ⟨n, _, run⟩ := bind_eq_ok run
      exact .inr ⟨n, (Result.ok_injective run).symm⟩
    · exact .inl (Result.ok_injective run).symm
  · exact .inl (Result.ok_injective run).symm

/-- The unpooled abort continues undecided. The pooled abort returns immediately. -/
theorem abort_choice {α : Type} {pooled spent : Bool} {region : Result Bool} {eligible : Prop}
    [Decidable eligible] {balance : Result U32} {keep out ordinary : α} {save : U32 → α}
    (run : (if pooled then (if spent = true then do
      let inside ← region
      if inside = true then ok keep
      else if eligible then do
        let n ← balance
        ok (save n)
      else ok keep
    else ok keep) else ok ordinary) = ok out) :
    out = ordinary ∨ out = keep ∨ ∃ n, out = save n := by
  split at run
  · exact .inr (pooled_stop run)
  · exact .inl (Result.ok_injective run).symm

end Layered.Nbe
