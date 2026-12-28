import Lean

/-! Saved `Environment` scope snapshot parity (#1316): an `Environment` saved before a top-level
`open`, inside `open ... in`, or modified on an unrelated extension keeps its own scoped extension
states (`parserExtension` tokens, custom `ScopedEnvExtension`s) when later scope operations run. -/

namespace SavedEnvTok
scoped notation "mySavedEnvTok" => Nat.zero
scoped notation "mySavedEnvTok2" => Nat.succ Nat.zero
end SavedEnvTok

open Lean PrettyPrinter in
initialize savedEnvBeforeRef : IO.Ref (Option Environment) ← IO.mkRef none

open Lean PrettyPrinter in
initialize savedEnvDuringRef : IO.Ref (Option Environment) ← IO.mkRef none

open Lean PrettyPrinter in
initialize savedEnvModifiedRef : IO.Ref (Option Environment) ← IO.mkRef none

open Lean in
initialize dummyExt : EnvExtension Nat ← registerEnvExtension (pure 0)

-- 1. Save an `Environment` before any `open SavedEnvTok`, plus a version derived via `modifyState`.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  savedEnvBeforeRef.set (some env)
  savedEnvModifiedRef.set (some (dummyExt.modifyState env (· + 1)))

-- 2. Inside `open SavedEnvTok in`: saved pre-open env (both raw and modified) still formats
--    `mySavedEnvTok` without guillemets (and `parserExtension` has no `mySavedEnvTok` token),
--    while the live env formats `«mySavedEnvTok»`. Also save the in-scope env before `in` pops.
/--
info: before=mySavedEnvTok|beforeMod=mySavedEnvTok|live=«mySavedEnvTok»|tokBefore=false|tokLive=true
-/
#guard_msgs in
open SavedEnvTok in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some saved := ← savedEnvBeforeRef.get | throwError "missing saved env"
  let some savedMod := ← savedEnvModifiedRef.get | throwError "missing saved mod env"
  let live ← getEnv
  savedEnvDuringRef.set (some live)
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok" |>.isSome
  IO.println s!"before={← fmtIn saved}|beforeMod={← fmtIn savedMod}|live={← fmtIn live}|tokBefore={hasTok saved}|tokLive={hasTok live}"

-- 3. After `open SavedEnvTok in` has popped: the env saved *during* `open SavedEnvTok in` still
--    sees `mySavedEnvTok` as a token, while the live env no longer does.
/--
info: during=«mySavedEnvTok»|after=mySavedEnvTok|tokDuring=true|tokAfter=false
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some during := ← savedEnvDuringRef.get | throwError "missing during env"
  let after ← getEnv
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok" |>.isSome
  IO.println s!"during={← fmtIn during}|after={← fmtIn after}|tokDuring={hasTok during}|tokAfter={hasTok after}"

-- 4. `#guard_msgs in open SavedEnvTok in ...`: a message with `MessageData.withContext` logged
--    inside `open ... in` is formatted by `#guard_msgs` after `in` pops, using the captured env.
/-- info: «mySavedEnvTok» -/
#guard_msgs in
open SavedEnvTok in
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let msg ← liftTermElabM <| addMessageContext m!"{mkIdent `mySavedEnvTok}"
  logInfo msg

-- 5. Top-level `open SavedEnvTok`: pre-open saved env still does not see `mySavedEnvTok` or
--    `mySavedEnvTok2`, while live env sees both.
section TopOpen
open SavedEnvTok

/--
info: before=mySavedEnvTok2|live=«mySavedEnvTok2»|tokBefore=false|tokLive=true
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some saved := ← savedEnvBeforeRef.get | throwError "missing saved env"
  let live ← getEnv
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok2)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok2" |>.isSome
  IO.println s!"before={← fmtIn saved}|live={← fmtIn live}|tokBefore={hasTok saved}|tokLive={hasTok live}"
end TopOpen
