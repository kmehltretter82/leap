import Lean
def f : Nat → Nat | 0 => 1 | n+1 => f n + 1
theorem a (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
theorem b (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
open Lean in
unsafe def showUsesImpl : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let es : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState env)).private
      for e in es do logInfo m!"{e.module} {e.isExported} {e.isMeta}"
@[implemented_by showUsesImpl] opaque showUses : Lean.CoreM Unit
#eval showUses
