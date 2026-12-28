import Lean
open Lean Elab Tactic Command

/-- A proof that takes at least this many milliseconds. -/
elab "pause " n:num : tactic => do
  let end_ := (← IO.monoMsNow) + n.getNat
  while (← IO.monoMsNow) < end_ do pure ()
/-- The same through the event loop. -/
elab "sleep " n:num : tactic => IO.sleep n.getNat.toUInt32

initialize counter : IO.Ref Nat ← IO.mkRef 0

/-- Write a cell that the module started with. -/
elab "count" : tactic => counter.modify (· + 1)
/-- Write it, and hide a failure to do so. -/
elab "try_count" : tactic => do
  try counter.modify (· + 1) catch _ => logInfo "the counter cannot be written"
elab "#counter" : command => do logInfo m!"{← counter.get}"

/-- Write a line to the module's journal. -/
def append (line : String) : CoreM Unit := do
  let h ← IO.FS.Handle.mk s!"{(← getEnv).mainModule}.journal" .append
  h.putStrLn line; h.flush
/-- Write to a file. -/
elab "note " s:str : tactic => append s.getString
elab "#note " s:str : command => liftCoreM (append s.getString)
/-- Log what a file holds. -/
elab "read_data" : tactic => do logInfo (← IO.FS.readFile "data.txt")
/-- Run another program. -/
elab "echo " s:str : tactic => do
  logInfo (← IO.Process.run { cmd := "echo", args := #["-n", s.getString] })

/-- Run the tactics and go back to the state before them. -/
elab "peek " ts:tacticSeq : tactic => withoutModifyingState (evalTactic ts)

/-- Elaborate the commands and go back to the environment before them. -/
elab "nothing_of " "{" cs:command* "}" : command => do
  let saved ← getEnv
  for c in cs do elabCommand c
  setEnv saved

/-- Close the goal with a term of another type, which only the kernel notices. -/
elab "cheat" : tactic => do (← getMainGoal).assign (mkConst ``True.intro); replaceMainGoal []

initialize owner : IO.Ref UInt32 ← IO.mkRef 0
/-- Remember this process as the module's own. -/
elab "#owner" : command => do owner.set (← IO.Process.getPID)
/-- End the process at once, unless it is the module's own. -/
elab "crash_in_a_child" : tactic => do
  if (← owner.get) != (← IO.Process.getPID) then IO.Process.forceExit 3

/-- Whether the environment has a declaration. -/
elab "#has " n:ident : command => do logInfo m!"{(← getEnv).contains n.getId}"

/-- Add a second theorem with the same proof, which the kernel checks at once. -/
initialize registerBuiltinAttribute {
  name := `twin
  descr := "a second theorem with the same proof"
  add := fun n _ _ => do
    let .thmInfo t ← getConstInfo n | throwError "not a theorem"
    match (← getEnv).addDeclCore 0 0 (.thmDecl { t with name := n ++ `twin }) none with
    | .ok env => setEnv env
    | .error e => throwError e.toMessageData (← getOptions) }

/-- What tactics and commands note in the environment. -/
initialize synced : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun s n => n :: s, addImportedFn := fun _ => [], asyncMode := .sync }
initialize branched : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun s n => n :: s, addImportedFn := fun _ => [], asyncMode := .local }
elab "record " n:ident : tactic => modifyEnv fun env => branched.addEntry (synced.addEntry env n.getId) n.getId
elab "#recorded" : command => do logInfo m!"{synced.getState (← getEnv)} {branched.getState (← getEnv)}"

/-- Note that the module needs an import. -/
elab "use_module " n:ident : tactic => recordExtraModUse n.getId false
/-- Record a module use, go back to the environment before it, and replay what that changed, as Aesop does. -/
elab "replay_use " n:ident : tactic => do
  let old ← getEnv
  recordExtraModUse n.getId false
  setEnv (← old.replayConsts old (← getEnv) (skipExisting := true))
