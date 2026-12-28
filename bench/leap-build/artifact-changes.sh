#!/usr/bin/env bash
# What `leap-elab artifact-changes` says of two builds of a module, for edits of many kinds, at each level at which an importer
# can have it, and `leap-elab import-changes` of all that is below two builds of an importer. Where the two builds have the same
# interface digest for a level, code included, it must say that nothing differs there.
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
base=$work/home/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/proj"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work" <<'PY'
import json, os, subprocess, sys
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj = work / "proj"
SOURCE = """module
/-- Of `f`. -/
public def f (n : Nat) : Nat := n + 1
@[expose] public def g (n : Nat) : Nat := n + 2
public theorem t (p : Prop) (h : p) : p := h
theorem hidden : 1 = 1 := rfl
public theorem gone : 1 = 1 := rfl
public structure S where
  x : Nat
"""
FILE = SOURCE.replace("module\n", "", 1).replace("public ", "").replace("@[expose] ", "")
none = {"added": [], "changed": [], "proofs": [], "moved": False, "uses": False, "imports": False, "tables": []}
differs = lambda text: {"differs": text}
# Each edit of `SOURCE`, with what is seen at each level: what is not named is empty. Which tables differ is only looked at where nothing does.
def end(text): return lambda s: s + text
def sub(a, b): return lambda s: s.replace(a, b, 1)
both = lambda seen: (seen, seen)
EDITS = {
    "a comment at the end": (end("-- comment\n"), {}, {}),
    "a comment before all": (sub("/-- Of", "-- comment\n/-- Of"), {}, {"moved": True}),
    "another doc comment": (sub("Of `f`.", "About `f`."), {}, {"changed": ["f"]}),
    "a public theorem": (end("public theorem new : 1 = 1 := rfl\n"), *both({"added": ["new"]})),
    "a private theorem": (end("theorem new : 1 = 1 := rfl\n"), {}, {"added": ["_private.A.0.new"]}),
    "another proof": (sub("p := h", "p := id h"), {}, {"proofs": ["t"], "moved": True}),
    "another statement": (sub("theorem t (p : Prop)", "theorem t (p : Prop) (_ : p)"), *both({"changed": ["t"]})),
    "a theorem removed": (sub("public theorem gone : 1 = 1 := rfl\n", ""), {"changed": ["gone"]}, {"changed": ["gone"], "moved": True}),
    "the body of a definition that is not exposed": (sub("n + 1", "n + 3"), *both({"changed": ["f"]})),
    "the body of an exposed definition": (sub("n + 2", "n + 3"), *both({"changed": ["g"]})),
    "a simp lemma": (end("@[simp] public theorem new (n : Nat) : g n = n + 2 := rfl\n"), *both(differs("records"))),
    "a structure": (end("public structure T where\n  y : Nat\n"), *both(differs("records"))),
    "an instance": (end("public instance : Inhabited S := ⟨⟨0⟩⟩\n"), *both(differs("records"))),
    "a notation": (end('notation "zero" => 0\n'), *both(differs(""))),
}
LEVELS = ("exported", "all")
(proj / "lakefile.toml").write_text('name = "proj"\n' + "".join(f'[[lean_lib]]\nname = "{name}"\n' for name in ("A", "Dep", "New", "Mid", "Top")))

def build(text, module="A"):
    (proj / f"{module}.lean").write_text(text)
    done = subprocess.run(["leap", "build", module, "--no-cache", "--offline", "-j", "2"], executable=leap, cwd=proj, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        env={**os.environ, "HOME": str(work / "home")}, timeout=300)
    assert done.returncode == 0, done.stdout
    artifact = dict(l.rsplit(" ", 1) for l in (proj / ".lake/leap/set/modules.txt").read_text().splitlines())[module]
    return next(p for p in (work / "home/.cache/leap/artifacts" / f"{artifact}.oleap", proj / f".lake/leap/set/artifacts/{artifact}.oleap") if p.exists())

def compare(pairs, *command):
    done = subprocess.run([leap, *(command or ("artifact-changes",))], input="".join(f"{a} {b}\n" for a, b in pairs), capture_output=True, text=True, env={**os.environ, "HOME": str(work / "home")})
    assert done.returncode == 0, done.stderr
    return [json.loads(line, object_hook=lambda found: {k: v for k, v in found.items() if k != "hashes"}) for line in done.stdout.splitlines()]

bad = []
def check(label, found, wanted):
    for level, want in zip(LEVELS, wanted):
        have = found[level]
        if "differs" in want: right = have.get("differs", "").startswith(want["differs"]) and "differs" in have
        else: right = "differs" not in have and all(have[k] == want.get(k, none[k]) for k in none if k != "tables") and (want or not have["tables"])
        if have["interface"] and have != {**none, "interface": True}: bad.append(f"{label}, {level}: the same interface, but {json.dumps(have)}")
        if not right: bad.append(f"{label}, {level}: {json.dumps(have)}, not {json.dumps(want)}")

first = build(SOURCE)
labels, built = list(EDITS), [build(edit(SOURCE)) for edit, *_ in EDITS.values()]
assert len({*built, first}) == len(built) + 1 - sum(p == first for p in built), "two edits with one artifact"
for label, found in zip(labels, compare([(first, b) for b in built])): check(label, found, EDITS[label][1:])
# The way back: what was added is gone.
back = compare([(built[labels.index("a public theorem")], first)])[0]
check("a public theorem undone", back, both({"changed": ["new"]}))
# A file outside the module system is seen whole by everyone.
plain = build(FILE)
check("another proof in a plain file", compare([(plain, build(FILE.replace("p := h", "p := id h")))])[0], both({"proofs": ["t"], "moved": True}))
check("a file that leaves the module system", compare([(first, plain)])[0], both(differs("")))
# All of a module's code is there for an importer, also what is private, as long as the module exports none.
HIDDEN = "module\ndef hidden (n : Nat) : Nat := n + 1\n"
hidden, body, public = build(HIDDEN), build(HIDDEN.replace("n + 1", "n + 2")), build(HIDDEN + "public def shown (n : Nat) : Nat := n\n")
found = compare([(hidden, body), (hidden, public)])
check("the body of a private definition", found[0], both({"changed": ["_private.A.0.hidden"]}))
check("the first public definition", found[1], (differs("whether it exports code"), differs("whether it exports code")))
# What a linter or a module's documentation says is a list of the module's, whose entries have other shapes.
VERSO = "module\nset_option doc.verso true\n/-! One text. -/\npublic theorem t : 1 = 1 := rfl\n"
check("a module's documentation in Verso", compare([(build(VERSO), build(VERSO.replace("One", "Two")))])[0], ({}, differs("entries of _private.Lean.DocString.Extension.0.Lean.versoModuleDocExt")))
# What changed below an importer, as it has it. Each time the importer is another too, so that it is built again.
files = {"Dep": "module\npublic theorem dep : 1 = 1 := rfl\n", "New": "module\npublic theorem fresh : 1 = 1 := rfl\n",
    "Mid": "module\npublic import Dep\npublic theorem mid : 1 = 1 := dep\n", "Top": "module\npublic import Mid\npublic theorem top : 1 = 1 := mid\n"}
def closure(n, edited={}, top=files["Top"]):
    for name, text in {**files, **edited}.items(): (proj / f"{name}.lean").write_text(text)
    return build(top + f"theorem again{n} : 1 = 1 := rfl\n", "Top")
first, whole = closure(0), closure(1, top=files["Top"].replace("import Mid", "import Mid\nimport all Mid"))
private, public = ({"Mid": files["Mid"].replace("import Dep\n", f"import Dep\n{how}import New\n")} for how in ("", "public "))
pairs = [(first, closure(2, private)), (first, closure(3, public)), (whole, closure(4, private, files["Top"].replace("import Mid", "import Mid\nimport all Mid"))),
    (first, closure(5, {"Dep": files["Dep"] + "public theorem more : 1 = 1 := rfl\ntheorem hidden : 1 = 1 := rfl\n"}))]
found = compare(pairs, "import-changes", os.path.realpath(work / "home/.cache/leap/toolchains" / os.environ["LEAN_ELAN"]))
mid = found[0].get("below", {}).get("Mid")
if mid != {**none, "imports": True} or len(found[0]["below"]) != 1: bad.append(f"a private import below: {json.dumps(found[0])}")
if found[1] != {"view": "New is new"}: bad.append(f"a public import below: {json.dumps(found[1])}")
if found[2] != {"view": "New is new"}: bad.append(f"a private import below `import all`: {json.dumps(found[2])}")
if found[3].get("below", {}).get("Dep", {}).get("added") != ["more"]: bad.append(f"a theorem two modules below: {json.dumps(found[3])}")
print("\n".join(bad))
assert not bad
print("leap-build artifact-changes: pass")
PY
