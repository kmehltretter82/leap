import Lean
open Lean Elab Tactic Command
/-! State that a module shares with what runs beside it: a file it reads on from, and cells, promises and locks that it put
into a cell of an import. -/

initialize lines : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none
def nextLine : IO String := do
  let some h ← lines.get | return "no file"
  return (← h.getLine).trimAscii.toString
/-- Read the first line of a file that stays open. -/
elab "#open_lines" : command => do
  lines.set (some (← IO.FS.Handle.mk "lines.txt" .read)); logInfo (← nextLine)
elab "#next_line" : command => do logInfo (← nextLine)
elab "next_line" : tactic => do logInfo (← nextLine)

initialize slot : IO.Ref (Option (IO.Ref Nat)) ← IO.mkRef none
elab "#fill_slot" : command => do slot.set (some (← IO.mkRef 0))
elab "set_slot " n:num : tactic => do if let some r ← slot.get then r.set n.getNat
elab "log_slot" : tactic => do if let some r ← slot.get then logInfo m!"{← r.get}"
elab "#slot" : command => do if let some r ← slot.get then logInfo m!"{← r.get}"

initialize promised : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
elab "#promise" : command => do promised.set (some (← IO.Promise.new))
elab "keep_promise" : tactic => do if let some p ← promised.get then p.resolve 1
elab "#kept" : command => do if let some p ← promised.get then logInfo m!"{← IO.hasFinished p.result?}"

initialize locked : IO.Ref (Option Std.BaseMutex) ← IO.mkRef none
elab "#lock" : command => do locked.set (some (← Std.BaseMutex.new))
elab "take_lock" : tactic => do if let some m ← locked.get then m.lock
elab "#free" : command => do if let some m ← locked.get then logInfo m!"{← m.tryLock}"

/-- The same with a cell that a command put into the environment. -/
initialize kept : EnvExtension (Option (IO.Ref Nat)) ← registerEnvExtension (pure none) (asyncMode := .sync)
elab "#keep" : command => do
  let r ← IO.mkRef 0
  modifyEnv (kept.setState · (some r))
elab "set_kept " n:num : tactic => do if let some r := kept.getState (← getEnv) then r.set n.getNat
elab "#kept_cell" : command => do if let some r := kept.getState (← getEnv) then logInfo m!"{← r.get}"

/-- A linter with a cell of its own. It counts definitions, and tells each theorem their number, whether `refused` is an axiom
by then, and whether `with_lemma` has its lemma. -/
initialize seen : IO.Ref Nat ← IO.mkRef 0
register_option linter.seen : Bool := { defValue := false }
initialize addLinter { run := fun stx => do
  unless (← getOptions).getBool `linter.seen do return
  if (stx.find? (·.isOfKind ``Lean.Parser.Command.definition)).isSome then seen.modify (· + 1)
  if (stx.find? (·.isOfKind ``Lean.Parser.Command.theorem)).isSome then
    let env ← getEnv
    let axioms := (env.find? `refused).map fun c => c matches .axiomInfo _
    logInfoAt stx m!"definitions before: {← seen.get}, refused is an axiom: {axioms}, lemma: {env.contains `with_lemma._simp_1_1}" }
