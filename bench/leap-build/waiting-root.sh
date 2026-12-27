#!/usr/bin/env bash
# A root that only imports waits for the kernel after an edit: it has no artifact and is in no set, a build with nothing
# changed has nothing to do, and what first needs the root gets it as a build that never waited makes it. Imports that the
# kernel refuses together are refused in the build itself, with the same error.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} LEAN_ELAN
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
for arm in waits fresh; do
  base=$work/$arm/home/.cache/leap/toolchains/$LEAN_ELAN
  mkdir -p "$(dirname "$base")" "$work/$arm/proj/Proj"
  ln -s "$scratch/deps/leap/$name" "$base"
  cp "$here/root/lean-toolchain" "$work/$arm/proj/lean-toolchain"
done
python3 -B - "$leap" "$work" <<'PY'
import json, os, shutil, subprocess, sys, threading
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj = work / "waits/proj"
modules = [f"M{i}" for i in range(12)]
(proj / "lakefile.toml").write_text("""name = "proj"
defaultTargets = ["Proj", "Other"]
[[lean_lib]]
name = "Proj"
[[lean_lib]]
name = "Other"
[[lean_lib]]
name = "Above"
[[lean_exe]]
name = "app"
root = "Proj"
""")
(proj / "Other.lean").write_text("import Proj.M1\ntheorem other : 1 = 1 := rfl\n")
(proj / "Above.lean").write_text("import Other\ntheorem above : 1 = 1 := other\n")
(proj / "Proj.lean").write_text("-- Only imports.\n" + "".join(f"import Proj.{m}\n" for m in modules))
source = {m: f"theorem {m}.t : {i} + 0 = {i} := rfl\n" for i, m in enumerate(modules)}
source["M0"] += 'def main : IO Unit := IO.println "ran"\n'
# The same lemma twice, as generated ones are: either stands for the other.
for m in ("M3", "M4"): source[m] += "theorem same (n : Nat) : n + 0 = n := rfl\n"
def write(m, text): source[m] = text; (proj / f"Proj/{m}.lean").write_text(text)
for m in modules: write(m, source[m])

def run(where, *args, options=("--no-cache", "--offline", "-j", "2")):
    done = subprocess.run(["leap", *args, *options], executable=leap, cwd=where / "proj", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        env={**os.environ, "HOME": str(where / "home")}, timeout=300)
    return done.returncode, done.stdout

def build(expected=0):
    code, out = run(work / "waits", "build")
    assert code == expected, out
    rows = [json.loads(line) for line in (proj / ".lake/leap/build/status.jsonl").read_text().splitlines()]
    return {row["module"]: row for row in rows}, out

def in_set(where): return dict(line.rsplit(" ", 1) for line in (where / "proj/.lake/leap/set/modules.txt").read_text().splitlines())

def fresh(*args):
    """A first build of the same sources, with a cache of its own: what it says, and its set."""
    where = work / "fresh"
    shutil.rmtree(where / "proj")
    shutil.copytree(proj, where / "proj", ignore=shutil.ignore_patterns(".lake"))
    for entry in (where / "home/.cache/leap").iterdir():
        if entry.name != "toolchains": shutil.rmtree(entry) if entry.is_dir() else entry.unlink()
    code, out = run(where, *(args or ("build",)))
    return code, out, in_set(where) if code == 0 else None

rows, _ = build()
assert "artifact" in rows["Proj"] and "Proj" in in_set(work / "waits"), rows["Proj"]

write("M5", source["M5"] + "theorem M5.new : 1 = 1 := rfl\n")
rows, out = build()
assert rows["Proj"].get("waiting") and "artifact" not in rows["Proj"], (rows["Proj"], out)
assert "Proj" not in in_set(work / "waits") and "Built Proj" in out, out
rows, out = build()
assert rows["Proj"].get("waiting") and all(row.get("cached") for row in rows.values()) and "up to date" in out, (rows, out)
print("after an edit the root waits, and a build with nothing changed has nothing to do")

def edit(m, name): write(m, source[m] + f"theorem {m}.{name} : 1 = 1 := rfl\n")

(proj / "Use.lean").write_text("import Proj\ntheorem use : 1 = 1 := M5.new\n#print axioms use\n")
def whole_again():
    rows, out = build()
    code, _, whole = fresh()
    assert code == 0 and "waiting" not in rows["Proj"] and in_set(work / "waits") == whole, (rows["Proj"], out)
code, out = run(work / "waits", "lean", "Use.lean")
assert code == 0 and "does not depend on any axioms" in out, out
whole_again()

# What takes the workspace's build as it is: `lake env lean`, and the export, which prints nothing else.
edit("M5", "more")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
code, out = run(work / "waits", "env", "lean", "Use.lean", options=())
assert code == 0 and "does not depend on any axioms" in out, out
# A script runs over the builds as they are, whatever became of the sources, and leaves the workspace's as it is. It has the root
# whether it imports it, and runs its `main`, or loads it by name.
edit("M5", "script")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
(proj / "Imports.lean").write_text("import Proj\ntheorem uses : 1 = 1 := M5.script\n")
(proj / "Loads.lean").write_text("""import Lean
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Proj }] {}
  IO.println s!"{env.contains `M5.script} {env.header.moduleNames.contains `Proj}"
""")
def script(name): return run(work / "waits", "env", "lean", "--run", name, options=())
before = in_set(work / "waits")
kept = (proj / "Proj/M5.lean").read_text()
(proj / "Proj/M5.lean").write_text("import (\n")
for name, says in (("Imports.lean", "ran\n"), ("Loads.lean", "true true\n")):
    code, out = script(name)
    assert code == 0 and out == says, (name, code, out)
(proj / "Proj/M5.lean").write_text(kept)
assert in_set(work / "waits") == before and "Proj" not in before, "a script changed the workspace's set"
text = (proj / "Proj.lean").read_text()
edit("M5", "scripted")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
(proj / "Proj.lean").write_text(text + "-- Changed.\n")
code, out = script("Imports.lean")
assert code == 1 and "Imports.lean:1:0: error: Proj has changed since leap's last build" in out and "leap build" in out, out
code, out = script("Loads.lean")
assert code == 1 and "Proj" in out and "true" not in out, out
(proj / "Proj.lean").write_text(text)
code, out = script("Imports.lean")
assert code == 0 and out == "ran\n", out
print("a script has the root as the last build left it")

edit("M5", "again")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
def export():
    done = subprocess.run(["leap", "export", "Proj"], executable=leap, cwd=proj, capture_output=True, text=True, env={**os.environ, "HOME": str(work / "waits/home")}, timeout=300)
    return done.returncode, done.stdout, done.stderr
# The export is of the last build, also when the sources changed since, and the same with the root committed.
while_waiting = export()
assert while_waiting[0] == 0 and '"again"' in while_waiting[1], (while_waiting[1][:2000], while_waiting[2])
sources = {name: (proj / name).read_text() for name in ("Proj.lean", "Proj/M5.lean")}
for name in sources: (proj / name).write_text("import (\n")
assert export() == while_waiting, "the export of a root that waits reads the sources"
for name, text in sources.items(): (proj / name).write_text(text)
code, out = run(work / "waits", "lean", "Use.lean")
assert code == 0, out
whole_again()
for name in sources: (proj / name).write_text("import (\n")
assert export() == while_waiting, "the export of the committed root differs"
for name, text in sources.items(): (proj / name).write_text(text)
# A build with nothing to do leaves what the export needs, whatever became of it.
edit("M5", "kept")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
now = export()
for record in (proj / ".lake/leap/waiting").glob("*.waits"): record.unlink()
rows, out = build()
assert all(row.get("cached") for row in rows.values()) and export() == now, (rows, out)
# Over other builds of its imports it is not built.
(proj / "Proj.lean").write_text(sources["Proj.lean"] + "\n")
edit("M5", "over")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
edit("M1", "over")
code, out = run(work / "waits", "build", "Other")
assert code == 0 and export()[0] == 1 and "not built" in export()[2], (out, export())
rows, _ = build()
assert "artifact" in rows["Proj"] and export()[0] == 0, (rows["Proj"], export()[2])

# An executable whose root waits, with nothing else to do.
edit("M5", "app")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
code, out = run(work / "waits", "build", "app")
assert code == 0 and "Proj" in in_set(work / "waits"), out
app = subprocess.run([proj / ".lake/build/bin/app"], cwd=proj, capture_output=True, text=True, env={**os.environ, "HOME": str(work / "waits/home")}, timeout=300)
assert app.returncode == 0 and app.stdout == "ran\n", app
print("what first needs the root has it committed, as a first build makes it")

# A module that turns into a root of imports alone: nothing keeps what it was, nor a module over it.
code, out = run(work / "waits", "build", "Above")
assert code == 0 and "Above" in in_set(work / "waits"), out
(proj / "Other.lean").write_text("import Proj.M1\n")
edit("M7", "other")
rows, _ = build()
assert rows["Other"].get("waiting") and not {"Other", "Above"} & in_set(work / "waits").keys(), (rows["Other"], in_set(work / "waits"))
code, out = run(work / "waits", "build", "Above")
assert code == 1 and "other" in out, out
print("an earlier artifact of a root that waits is in no set")

# A root that Lake built once, with something in it, and that leap has built since: Lake's old build is not taken for the last one,
# also when the root waited and the builds it was over are gone.
mixed = work / "mixed"
(mixed / "home/.cache/leap").mkdir(parents=True)
shutil.copytree(work / "waits/home/.cache/leap/toolchains", mixed / "home/.cache/leap/toolchains", symlinks=True)
(mixed / "proj/Lib").mkdir(parents=True)
shutil.copy(proj / "lean-toolchain", mixed / "proj/lean-toolchain")
(mixed / "proj/lakefile.toml").write_text('name = "mixed"\n[[lean_lib]]\nname = "Lib"\n[[lean_lib]]\nname = "Root"\n')
(mixed / "proj/Lib.lean").write_text("".join(f"import Lib.M{i}\n" for i in range(6)))
for i in range(6): (mixed / f"proj/Lib/M{i}.lean").write_text(f"def m{i} := 0\n")
(mixed / "proj/Root.lean").write_text('import Lib.M0\ndef root := "of Lake"\n')
lake = Path(os.environ["ELAN_HOME"]) / "toolchains" / os.environ["LEAN_ELAN"] / "bin/lake"
subprocess.run([lake, "build", "Root"], cwd=mixed / "proj", check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
(mixed / "proj/Script.lean").write_text('import Root\ndef main : IO Unit := IO.println s!"{m0}"\n')
mixed_script = lambda: run(mixed, "env", "lean", "--run", "Script.lean", options=())
def mixed_build(*targets):
    code, out = run(mixed, "build", "--no-olean", *targets)
    assert code == 0, out
    return {row["module"]: row for row in map(json.loads, (mixed / "proj/.lake/leap/build/status.jsonl").read_text().splitlines())}
mixed_build("Lib")
(mixed / "proj/Root.lean").write_text("import Lib.M0\n")
(mixed / "proj/Lib/M0.lean").write_text("def m0 := 1\n")
rows = mixed_build("Lib", "Root")
assert rows["Root"].get("waiting"), rows["Root"]
assert mixed_script() == (0, "1\n"), mixed_script()
(mixed / "proj/Lib/M0.lean").write_text("def m0 := 2\n")
mixed_build("Lib")
code, out = mixed_script()
assert code == 1 and "Lake's build of Root is older than leap's, which leap no longer has" in out, out
mixed_build("Lib", "Root")
assert mixed_script() == (0, "2\n"), mixed_script()
# The same when Lake has built all the others since: its build of the root is the old one still, which has `root`.
(mixed / "proj/Root.lean").write_text("import Std\n")
(mixed / "proj/Lib/M0.lean").write_text("def m0 := 3\n")
rows = mixed_build("Lib", "Root")
assert rows["Root"].get("waiting"), rows["Root"]
(mixed / "proj/Script.lean").write_text("import Root\ndef main : IO Unit := IO.println root\n")
code, out = mixed_script()
assert code == 1 and "root" in out and "of Lake" not in out, out
subprocess.run([lake, "build", "Lib"], cwd=mixed / "proj", check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
assert mixed_script() == (code, out), mixed_script()
subprocess.run([lake, "build", "Root"], cwd=mixed / "proj", check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
(mixed / "proj/Script.lean").write_text("import Root\ndef main : IO Unit := IO.println \"of the new one\"\n")
assert mixed_script() == (0, "of the new one\n"), mixed_script()
print("Lake's older build of a root that waited is not taken for its last one")

# A linter that looks for a file at the end of the root, silently, or at the root's own file name, or that has a message: the root is committed, as what needs it
# later could not build it as it was. The next build asks again whether the file is there. A script runs over the root whatever the linter would
# say by now.
plain, root = source["M11"], (proj / "Proj.lean").read_text()
(proj / "Proj.lean").write_text(root + "-- Looks.\n")
linter = """import Lean
open Lean Elab Command
initialize addLinter { run := fun stx => do
  if stx.isOfKind ``Parser.Command.eoi && (← getMainModule) == `Proj then
    if ← QUESTION then logWarning "the file is there" }
"""
(proj / "Runs.lean").write_text("import Proj\n")
for question in ('System.FilePath.pathExists "warn"', '(try discard <| IO.FS.realPath "warn"; pure true catch _ => pure false)'):
    write("M11", linter.replace("QUESTION", question))
    rows, out = build()
    assert "artifact" in rows["Proj"] and "the file is there" not in out, (rows["Proj"], out)
    (proj / "warn").write_text("")
    code, out = script("Runs.lean")
    assert code == 0 and out == "ran\n", (question, out)
    # What a path leads to is not in a module's key, as it is in none of Lake's traces.
    if "realPath" not in question:
        rows, out = build()
        assert "the file is there" in out, (question, out)
        code, out = run(work / "waits", "build", "--wfail")
        assert code == 1 and "the file is there" in out, (question, out)
    (proj / "warn").unlink()
write("M11", linter.replace("QUESTION", 'pure ((← getFileName).endsWith "absent")'))
rows, out = build()
assert "artifact" in rows["Proj"] and "the file is there" not in out, (rows["Proj"], out)
write("M11", linter.replace("← QUESTION", "true"))
rows, out = build()
assert "artifact" in rows["Proj"] and "the file is there" in out, (rows["Proj"], out)
# With the edits undone, only the root is left to build: it is not left waiting.
write("M11", plain)
(proj / "Proj.lean").write_text(root)
rows, _ = build()
assert "artifact" in rows["Proj"], rows["Proj"]
print("what a linter reads at the end of the root is read again")

# The root changes while the build runs, before it is elaborated: into other imports, whose build is not the first's, and
# into more than imports, which the kernel gets in this build.
kept = source["M9"]
def rewrites(name, text, more=""):
    return kept + f"""theorem M9.{name} : 1 = 1 := rfl
#eval show IO Unit from do
  {more}IO.FS.writeFile "Proj.lean" {json.dumps(text)}
"""
write("M9", rewrites("imports", root + "-- Changed.\n"))
rows, _ = build()
assert rows["Proj"].get("waiting") and (proj / "Proj.lean").read_text() != root, rows["Proj"]
(proj / "Proj.lean").write_text(root)
rows, _ = build()
assert "artifact" in rows["Proj"] and not rows["Proj"].get("cached"), rows["Proj"]
# The module lists a directory, so that no cache has it, and says that it ran: the root alone is built again.
write("M9", rewrites("declares", root + "theorem more : 1 = 1 := rfl\n",
    'let _ ← System.FilePath.readDir "."\n  IO.FS.withFile "ran" .append fun h => h.putStrLn "ran"\n  '))
rows, out = build()
assert "artifact" in rows["Proj"] and "Proj" in in_set(work / "waits"), (rows["Proj"], out)
assert (proj / "ran").read_text() == "ran\n", (proj / "ran").read_text()
(proj / "Proj.lean").write_text(root)
write("M9", kept)
edit("M5", "back")
rows, out = build()
assert rows["Proj"].get("waiting"), (rows["Proj"], out)
print("a root that changes during the build is built as it was read")

# A linter that asks the kernel at the end of the root about what an edit just made. The kernel answers over all of the
# root's imports. After the first such build the root does not wait. With an effect before the question, that effect is
# there once, in the first build too.
source["M5"] += "def flag : Bool := true\n"
os.mkfifo(proj / "line")
for effect in ("", """
    let line ← IO.FS.withFile "line" .read fun h => h.getLine
    unless line == "one\\n" do throwError "not the line: {line}" """, """
    IO.println "asked"
    if ← System.FilePath.pathExists "asked" then throwError "asked twice"
    IO.FS.writeFile "asked" "" """):
    write("M11", """import Lean
open Lean Elab Command
initialize addLinter { run := fun stx => do
  if stx.isOfKind ``Parser.Command.eoi && (← getMainModule) == `Proj then""" + effect + """
    unless (Kernel.isDefEq (← getEnv) {} (mkConst `flag) (mkConst ``Bool.true)).toOption == some true do
      logError "the kernel says otherwise" }
""")
    write("M5", source["M5"])
    # Another text of the root, of which no build knows that it asks.
    root += "-- Asks.\n"
    (proj / "Proj.lean").write_text(root)
    for name in ("first", "second"):
        # What is read from a pipe is gone.
        writer = threading.Thread(target=lambda: (proj / "line").write_text("one\n"), daemon=True)
        if "getLine" in effect: writer.start()
        rows, out = build()
        assert "artifact" in rows["Proj"] and "says otherwise" not in out and (proj / "asked").exists() == ("writeFile" in effect), (rows["Proj"], out)
        if "getLine" in effect: writer.join(10); assert not writer.is_alive()
        (proj / "asked").unlink(missing_ok=True)
        edit("M6", f"{name}{len(effect)}")
write("M5", source["M5"].replace("flag : Bool := true", "flag : Bool := false"))
rows, out = build(1)
assert "says otherwise" in out, out
(proj / "asked").unlink()
write("M5", source["M5"].replace("flag : Bool := false", "flag : Bool := true"))
(proj / "line").unlink()
write("M11", plain)
rows, _ = build()
print("what asks the kernel about the root's imports has its answer")

# Two axioms of one name and another type: only the kernel's view of all imports has both.
write("M7", source["M7"] + "axiom clash : Nat\n")
write("M8", source["M8"] + "axiom clash : Bool\n")
rows, out = build(1)
code, first, _ = fresh()
said = lambda out: [line for line in out.splitlines() if "clash" in line]
assert code == 1 and said(out) and said(out) == said(first) and rows["Proj"]["status"] == "failed", (out, first)
print("imports that clash fail the build itself, with a first build's error")

# A theorem twice whose statement has another name of both: each means its own module's.
for m in ("M7", "M8"): write(m, "theorem p : True := True.intro\ntheorem q : p = p := rfl\n")
code, out = run(work / "waits", "build")
first, said_first, _ = fresh()
assert code == first and "waiting" not in (proj / ".lake/leap/build/status.jsonl").read_text(), (out, said_first)
print("a repeated name that only looks the same is left to the kernel")
print("leap-build waiting-root: pass")
PY
