import Lean
theorem a (x y : Nat) (h : x = y) : y = x := by grind
theorem b (x y : Nat) (h : x = y) : y = x := by grind
def f : Nat → Nat | 0 => 1 | n+1 => f n + 1
theorem c (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
theorem d (x : Nat) (h : x = 0) : f x = 1 := by grind [f]
theorem e (p q : Prop) (h : p ∧ q) : q ∧ p := by grind
theorem g (p q : Prop) (h : p ∨ q) : q ∨ p := by grind
theorem k (xs : List Nat) (h : x ∈ xs) : x ∈ xs ++ [1] := by grind
theorem l (xs : List Nat) (h : x ∈ xs) : x ∈ xs ++ [1] := by grind
theorem m (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem n (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
open Lean in
unsafe def showUsesImpl : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let es : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState env)).private
      for e in es do logInfo m!"{e.module} {e.isExported} {e.isMeta}"
@[implemented_by showUsesImpl] opaque showUses : Lean.CoreM Unit
#eval showUses
