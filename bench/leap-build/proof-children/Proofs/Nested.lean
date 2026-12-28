import Proofs.Tools
/-! What later commands ask of the declarations that a proof made. -/

theorem matched (n : Nat) : 0 ≤ n := by
  pause 100
  exact match n with
    | 0 => Nat.le_refl 0
    | k + 1 => Nat.zero_le (k + 1)

#check @matched.match_1_1

/-! Its equations stay with the proof: no realizations are enabled for it here. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftCoreM do
  for n in [`matched.match_1_1.splitter, `matched.match_1_1.eq_1, `matched.match_1_1.congr_simp] do
    try logInfo m!"{← realizeGlobalConst (mkIdent n)}" catch e => logInfo e.toMessageData

#print axioms matched

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.map₂.toList.map (·.1) |>.filter (`matched).isPrefixOf |>.toArray.qsort Name.lt
  logInfo m!"{names}"
