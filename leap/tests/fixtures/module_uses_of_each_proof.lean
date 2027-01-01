import Lean

/-! Each proof is elaborated in its own branch of the environment, so Lean code that records a module use in one
(`recordExtraModUseCore`) does not see what an earlier proof recorded, and records it again. What the command itself
recorded, each later proof sees. -/

open Lean Elab Tactic Command Meta

/-- The uses of `modules` recorded in all branches, or in this one, oldest first, and how often each was recorded in a row. -/
unsafe def showUsesImpl (modules : List Name) (branch : Bool) : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let entries : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState (asyncMode := if branch then .local else .sync) env)).private
      let mut lines : Array (String × Nat) := #[]
      for e in entries do
        unless modules.contains e.module do continue
        let line := s!"{e.module} {e.isExported} {e.isMeta}"
        if let some (last, n) := lines.back? then
          if last == line then
            lines := lines.pop.push (line, n + 1)
            continue
        lines := lines.push (line, 1)
      logInfo ("\n".intercalate (lines.map fun (line, n) => s!"{n} {line}").toList)
@[implemented_by showUsesImpl] opaque showUsesIn (modules : List Name) (branch : Bool) : CoreM Unit
def showUses (modules : List Name) (branch := false) : CoreM Unit := showUsesIn modules branch

theorem grind₁ (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem grind₂ (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem grind₃ (a c : Nat) (h : a < c) : ¬ (c ≤ a) := by grind
/-- info: 3 Init.Grind.Norm false false -/
#guard_msgs in
#eval showUses [`Init.Grind.Norm]

def f : Nat → Nat
  | 0 => 1
  | n + 1 => n + 2

theorem pattern₁ : f 0 = 1 := by grind [f]
theorem pattern₂ : f 3 = 4 := by grind [f]
/-- info: 2 Init.Data.Nat.Basic false false -/
#guard_msgs in
#eval showUses [`Init.Data.Nat.Basic]

elab "uses " x:ident : tactic => do recordExtraModUseFromDecl (isMeta := false) x.getId

/-- Twice in one proof is once. -/
theorem tactic₁ : True := by uses List.length_map; uses List.length_map; trivial
theorem tactic₂ : True := by uses List.length_map; trivial
/-- info: 2 Init.Data.List.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.List.Lemmas]

-- What a proof recorded, the commands after it do not see.
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `List.length_map
-- And now each proof sees it.
theorem tactic₃ : True := by uses List.length_map; trivial
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `List.length_map
/-- info: 3 Init.Data.List.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.List.Lemmas]

/-- A proof inside a definition is no branch of its own. -/
def inside₁ : { n : Nat // n = n } := ⟨0, by uses Array.size_map; trivial⟩
def inside₂ : { n : Nat // n = n } := ⟨0, by uses Array.size_map; trivial⟩
/-- info: 1 Init.Data.Array.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.Array.Lemmas]

/-- The proof's environment before it recorded a use, with those of the one after it copied to it, twice. -/
elab "copies " x:ident : tactic => do
  let before ← getEnv
  recordExtraModUseFromDecl (isMeta := false) x.getId
  let after ← getEnv
  setEnv (copyExtraModUses after (copyExtraModUses after before))

theorem copied₁ : True := by copies Option.map_map; trivial
theorem copied₂ : True := by copies Option.map_map; uses Option.map_map; trivial
/-- info: 2 Init.Data.Option.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.Option.Lemmas]

/-! What a branch sees when proofs and commands have recorded the same entry: only the occurrences of its own and of the
commands before it. -/

def both : List Name := [`Init.Data.Fin.Lemmas, `Init.Data.BitVec.Lemmas]
elab "shows_branch" : tactic => do showUses both (branch := true)

theorem mixed₁ : True := by uses Fin.ext; uses BitVec.add_comm; trivial
/--
info: 1 Init.Data.BitVec.Lemmas false false
1 Init.Data.Fin.Lemmas false false
-/
#guard_msgs in
theorem mixed₂ : True := by uses BitVec.add_comm; uses Fin.ext; shows_branch; trivial
/-- info: -/
#guard_msgs in
#eval showUses both (branch := true)
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `Fin.ext
/-- info: 1 Init.Data.Fin.Lemmas false false -/
#guard_msgs in
#eval showUses both (branch := true)
/--
info: 1 Init.Data.Fin.Lemmas false false
2 Init.Data.BitVec.Lemmas false false
2 Init.Data.Fin.Lemmas false false
-/
#guard_msgs in
#eval showUses both
/--
info: 1 Init.Data.Fin.Lemmas false false
1 Init.Data.BitVec.Lemmas false false
-/
#guard_msgs in
theorem mixed₃ : True := by uses Fin.ext; uses BitVec.add_comm; shows_branch; trivial
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `BitVec.add_comm
/--
info: 1 Init.Data.Fin.Lemmas false false
1 Init.Data.BitVec.Lemmas false false
-/
#guard_msgs in
#eval showUses both (branch := true)
/--
info: 1 Init.Data.Fin.Lemmas false false
2 Init.Data.BitVec.Lemmas false false
2 Init.Data.Fin.Lemmas false false
2 Init.Data.BitVec.Lemmas false false
-/
#guard_msgs in
#eval showUses both
