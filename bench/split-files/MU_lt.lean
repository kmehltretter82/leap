import Lean
theorem a (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem b (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem c (a c : Nat) (h : a < c) : ¬ (c ≤ a) := by grind
open Lean in
unsafe def showUsesImpl : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let es : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState env)).private
      for e in es do logInfo m!"{e.module} {e.isExported} {e.isMeta}"
@[implemented_by showUsesImpl] opaque showUses : Lean.CoreM Unit
#eval showUses
