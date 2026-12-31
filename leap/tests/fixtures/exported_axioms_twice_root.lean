module

import CompPoly.Data.Bytes.Bias
meta import Lean.Elab.Command

open Lean in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `CompPoly.Data.Bytes.Bias | throwError "no module"
  let d := env.header.moduleData[i.toNat]!
  let n := `probeCast.congr_simp
  logInfo m!"names {(d.constNames.filter (· == n)).size}, constants {(d.constants.filter (·.name == n)).size}"
