import Lean

/-! Saved `Environment` scope snapshot parity (#1316): an `Environment` saved before a top-level
`open`, inside `open ... in`, or modified on an unrelated extension keeps its own scoped extension
states (`parserExtension` tokens) when later scope operations run. -/

namespace SavedEnvTok
scoped notation "mySavedEnvTok" => Nat.zero
scoped notation "mySavedEnvTok2" => Nat.succ Nat.zero
end SavedEnvTok

-- 1. `#guard_msgs in open SavedEnvTok in ...`: a message with `MessageData.withContext` logged
--    inside `open ... in` is formatted by `#guard_msgs` after `in` pops, using the captured env.
/-- info: «mySavedEnvTok» -/
#guard_msgs in
open SavedEnvTok in
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let msg ← liftTermElabM <| addMessageContext m!"{mkIdent `mySavedEnvTok}"
  logInfo msg

-- 2. Nested `open ... in` and top-level `open` inside `section`/`end`: an `Environment` saved
--    before `open` (both raw and modified on an unrelated extension) and an `Environment` saved
--    inside `open ... in` each retain their own `parserExtension` token state after later scope ops.
/--
info: before=mySavedEnvTok|beforeMod=mySavedEnvTok|during=«mySavedEnvTok»|after=mySavedEnvTok|tokBefore=false|tokDuring=true|tokAfter=false|topBefore=mySavedEnvTok2|topLive=«mySavedEnvTok2»|topTokBefore=false|topTokLive=true
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let fmtIn (e : Environment) (id : Name) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent id)).pretty
  let hasTok (e : Environment) (tok : String) :=
    (Parser.parserExtension.getState e).tokens.find? tok |>.isSome
  let envBefore ← getEnv
  let envBeforeMod ← withEnv envBefore do
    Lean.addDocStringCore `SavedEnvTok.dummy "doc"
    getEnv
  let duringRef ← IO.mkRef (none : Option Environment)
  elabCommand (← `(command| open SavedEnvTok in def _savedScopeHelper : Nat := 0))
  -- Also capture an environment while `SavedEnvTok` is open inside a section, then close it.
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SavedEnvTok))
  duringRef.set (some (← getEnv))
  let topLive ← getEnv
  elabCommand (← `(command| end))
  let envAfter ← getEnv
  let some envDuring := ← duringRef.get | throwError "missing during env"
  IO.println <|
    s!"before={← fmtIn envBefore `mySavedEnvTok}|" ++
    s!"beforeMod={← fmtIn envBeforeMod `mySavedEnvTok}|" ++
    s!"during={← fmtIn envDuring `mySavedEnvTok}|" ++
    s!"after={← fmtIn envAfter `mySavedEnvTok}|" ++
    s!"tokBefore={hasTok envBefore "mySavedEnvTok"}|" ++
    s!"tokDuring={hasTok envDuring "mySavedEnvTok"}|" ++
    s!"tokAfter={hasTok envAfter "mySavedEnvTok"}|" ++
    s!"topBefore={← fmtIn envBefore `mySavedEnvTok2}|" ++
    s!"topLive={← fmtIn topLive `mySavedEnvTok2}|" ++
    s!"topTokBefore={hasTok envBefore "mySavedEnvTok2"}|" ++
    s!"topTokLive={hasTok topLive "mySavedEnvTok2"}"
