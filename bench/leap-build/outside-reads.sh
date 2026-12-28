#!/usr/bin/env bash
# outside-reads.sh: outside_reads.py on a small project whose own elaborators, initializers, linters, tasks and C functions
# reach outside their process in ways of their own, next to modules that don't. LEAP names the binary.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} LEAN_ELAN
mkdir -p "$w/home/.cache/leap/toolchains"
ln -s "${SCRATCH:-$HOME/code/leap-scratch}/deps/leap/$name" "$w/home/.cache/leap/toolchains/$LEAN_ELAN"
mkdir -p "$w/p/Ways"; cd "$w/p"
cp "$repo/leap/lean-meta/lean-toolchain" .
printf 'name = "ways"\ndefaultTargets = ["Ways"]\n[[lean_lib]]\nname = "Ways"\n' > lakefile.toml
echo 1 > data.txt; mkdir d; echo 2 > d/x
cat > Ways/Tools.lean <<'L'
import Lean
open Lean Elab Command Term
/-- An action kept in a reference and run from there. -/
initialize kept : IO.Ref (IO Nat) ← IO.mkRef (return (← IO.FS.readFile "data.txt").length)
@[extern "getppid"] opaque parentId : Unit → UInt32
elab "by_file" : term => return mkNatLit (← IO.FS.lines "data.txt").size
elab "by_reference" : term => do return mkNatLit (← (← kept.get))
elab "by_task" : term => do
  let t ← IO.asTask (return (← IO.FS.readBinFile "d/x").size)
  return mkNatLit (← IO.ofExcept t.get)
elab "by_directory" : term => return mkNatLit (← System.FilePath.readDir "d").size
elab "by_metadata" : term => return mkNatLit (← System.FilePath.pathExists "data.txt").toNat
elab "by_environment" : term => return mkNatLit ((← IO.getEnv "HOME").getD "").length.succ.succ
elab "by_process" : term => return mkNatLit (← IO.Process.output { cmd := "cat", args := #["data.txt"] }).stdout.length
elab "by_c" : term => return mkNatLit (min 1 (parentId ()).toNat)
elab "by_clock" : term => return mkNatLit (min 1 (← IO.monoNanosNow))
elab "by_random" : term => return mkNatLit (← IO.getRandomBytes 4).size
elab "by_kernel" : term => do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkNatLit 7))
  return e
elab "by_refusal" : term => do
  try withOptions (·.setBool `Elab.async false) do
    addDecl (.thmDecl { name := `refused, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
  catch _ => return mkNatLit 1
  return mkNatLit 0
elab "by_rollback" : term => do
  let env ← getEnv
  withOptions (·.setBool `Elab.async false) do
    addDecl (.thmDecl { name := `taken_back, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  let there := (← getEnv).contains `taken_back
  setEnv env
  return mkNatLit there.toNat
elab "by_seed" : term => return mkNatLit (min 1 (← IO.rand 1 9))
elab "by_search_path" : term => return mkNatLit (← searchPathRef.get).length
elab "by_nothing" : term => do return mkNatLit (← getEnv).header.moduleNames.size.succ.succ
L
cat > Ways/Linter.lean <<'L'
import Lean
open Lean Elab Command
initialize addLinter { run := fun _ => do discard <| IO.FS.readFile "data.txt" }
L
cat > Ways/Start.lean <<'L'
import Lean
initialize atStart : Nat ← return (← IO.FS.readFile "data.txt").length
L
for by in file reference task directory metadata environment process c clock random kernel refusal rollback seed search_path nothing; do
  printf 'import Ways.Tools\ndef x_%s : Nat := by_%s\n' "$by" "$by" > "Ways/By_$by.lean"
done
printf 'import Ways.Linter\ndef x_linter : Nat := 1\n' > Ways/By_linter.lean
printf 'import Ways.Start\ndef x_start : Nat := 1\n' > Ways/By_start.lean
printf 'axiom two : 1 = 2\n' > Ways/By_axiom.lean
printf 'theorem small : 10 < 11 := by native_decide\n' > Ways/By_evaluation.lean
printf 'import Std.Tactic.BVDecide\ntheorem bits (x y : BitVec 8) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_decide\n' > Ways/By_solver.lean
printf 'theorem plain : 1 + 1 = 2 := rfl\n' > Ways/Plain.lean
ls Ways | sed 's/\.lean$//; s/^/import Ways./' > Ways.lean
HOME=$w/home OUTSIDE_READS=1 python3 -B "$here/outside_reads.py" "$leap" "$w/p" "$@" | tee "$w/found"
bad=0
# MODULE MARK: a module that MARK stands for. Without a mark, one that has none of those that keep it from being kept.
while read -r module mark; do
  line=$(grep "^  Ways\.$module:" "$w/found") || { echo "$module has no record"; bad=1; continue; }
  if [ -n "$mark" ]; then [[ $line == *"$mark"* ]] || { echo "$module lacks the mark \"$mark\""; bad=1; }
  else ! [[ $line =~ outside|kernel|axiom|another ]] || { echo "marked without a reason: $line"; bad=1; }; fi
done <<'L'
Plain
By_nothing
Tools
By_file IO.FS.Handle.mk
By_reference IO.FS.Handle.mk
By_task IO.FS.Handle.mk
By_start IO.FS.Handle.mk
By_linter by a linter: IO.FS.Handle.mk
By_directory System.FilePath.readDir
By_metadata System.FilePath.metadata
By_environment IO.getEnv
By_process IO.Process.spawn
By_c C code
By_solver IO.Process.spawn
By_clock IO.monoNanosNow
By_random IO.getRandomBytes
By_kernel an answer of the kernel
By_refusal a refusal of the kernel
By_rollback a trial of the kernel
By_seed what the start of the process kept
By_search_path what the start of the process kept
By_axiom an axiom of its own
By_evaluation an axiom of its own
L
# Without the marks, the trace alone has to find those that leave one: it is what a way out that nobody thought of would show.
for module in By_{file,reference,task,start,linter,directory,metadata,process,solver}; do
  grep -q "^without marks:.* Ways\.$module\( \|$\)" "$w/found" || { echo "the trace does not show what $module does"; bad=1; }
done
# What the start reads and keeps as a text is part of each record.
for root in one two; do
  echo "-- $root" >> Ways/Plain.lean  # The cache doesn't have it.
  (export HOME=$w/home LEAN_MANUAL_ROOT=https://$root/ LEAP_ASKED=$w/asked-$root; exec -a leap "$leap" build --no-cache Ways.Plain) > "$w/built" 2>&1 || { cat "$w/built"; bad=1; }
  grep -aqF "[\"Lean.manualRoot\",\"https://$root/\"]" "$w/asked-$root/Ways.Plain" || { echo "a record lacks the text that the start read"; bad=1; }
done
exit $bad
