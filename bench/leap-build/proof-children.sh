#!/usr/bin/env bash
# A module's long proofs in child processes: the project proof-children/ built from scratch without recorded proof
# times, where every proof runs in place, and again with the times of that build, where the long ones get children.
# Exit codes, messages, artifacts and effects outside the build have to agree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
mkdir -p "$HOME/.cache/leap/toolchains" "$work/bin"
ln -s "$scratch/deps/leap/$name" "$HOME/.cache/leap/toolchains/$LEAN_ELAN"
ln -s "$leap" "$work/bin/leap"
cp -r "$here/proof-children" "$work/project"
echo "$LEAN_TOOLCHAIN" > "$work/project/lean-toolchain"
python3 -B - "$work" <<'PY'
import json, os, re, shutil, subprocess, sys

work = sys.argv[1]
project = f"{work}/project"
state = f"{project}/.lake/leap"
times = f"{state}/proof-times"
MODULES = ["Reverse", "Names", "Environment", "Outside", "Messages", "Readers", "Counters", "Refused"]


def build(keep, every=False):
    """A build from scratch but for the recorded times when `keep`: what it left, and each module's children. With
    `every`, each proof has one."""
    if keep: shutil.copytree(times, f"{work}/times", dirs_exist_ok=True)
    shutil.rmtree(state, ignore_errors=True)
    cache = f"{os.environ['HOME']}/.cache/leap"
    for entry in os.listdir(cache):
        if entry != "toolchains": shutil.rmtree(f"{cache}/{entry}", ignore_errors=True)
    if keep: shutil.copytree(f"{work}/times", times)
    with open(f"{project}/journal.txt", "w"): pass
    # One module at a time leaves build slots for the children.
    run = subprocess.run([f"{work}/bin/leap", "build", "--offline", *(["-j", "1"] if keep else [])], cwd=project,
                         env={**os.environ, **({"LEAP_TEST_PROOF_CHILDREN": "all"} if every else {})}, capture_output=True, text=True, timeout=300)
    rows = {r["module"]: r for r in map(json.loads, open(f"{state}/build/status.jsonl")) if "module" in r}
    messages = {m: open(p).read() if os.path.exists(p := f"{state}/build/Proofs.{m}.messages") else "" for m in MODULES}
    journal = open(f"{project}/journal.txt").read()
    result = {"exit": run.returncode, "journal": journal, **{f"messages of {m}": messages[m] for m in MODULES},
              **{f"artifact of {m}": rows[f"Proofs.{m}"].get("artifact") for m in MODULES}}
    return result, {m: rows[f"Proofs.{m}"].get("proofChildren", 0) for m in MODULES}, run.stdout + run.stderr


def leave_times():
    """The times of the module that fails, from a version of it that builds."""
    file = f"{project}/Proofs/Refused.lean"
    text = open(file).read()
    open(file, "w").write(re.sub(r"^  (decide|cheat)$", "  sorry", text, flags=re.M))
    subprocess.run([f"{work}/bin/leap", "build", "--offline"], cwd=project, capture_output=True, timeout=300)
    open(file, "w").write(text)


first, none, log = build(False)
leave_times()
second, children, log2 = build(True)
third, all_children, _ = build(True, every=True)
failed = [f"{k}:\n--- in place\n{first[k]}\n--- with {what}\n{other[k]}" for what, other in (("children", second), ("every proof in a child", third))
          for k in first if first[k] != other[k]]
if any(none.values()): failed.append(f"a build without recorded times had children: {none}")
idle = [m for m in MODULES if not children[m]]
if idle: failed.append(f"no children in {idle}:\n{log2}")
if "kernel" not in first["messages of Refused"] or "definitions so far: 2" not in first["messages of Readers"]:
    failed.append(f"unexpected messages:\n{log}")
print("children:", children, "at most:", all_children)
if failed: sys.exit("\n\n".join(failed))
PY
echo "proof children agree with proofs in place"
