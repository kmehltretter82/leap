#!/usr/bin/env bash
# A module's long proofs in child processes: the project proof-children/ built from scratch without recorded proof
# times, where every proof runs in place, and again with the times of that build, where the long ones get children,
# with a child for every proof, and with children that all give their proofs back. Then one file checked twice by `lean`.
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
ln -s "$leap" "$work/bin/lean"
cp -r "$here/proof-children" "$work/project"
echo "$LEAN_TOOLCHAIN" > "$work/project/lean-toolchain"
python3 -B - "$work" <<'PY'
import glob, json, os, re, shutil, signal, subprocess, sys, time

work = sys.argv[1]
project = f"{work}/project"
state = f"{project}/.lake/leap"
times = f"{state}/proof-times"
MODULES = ["Reverse", "Names", "Environment", "Outside", "Messages", "Readers", "Counters", "Refused", "Crash", "Grind", "After", "Waiting", "Peek", "Nested", "HiddenAgain", "Discarded", "Written",
           "Lines", "Locked", "Promised", "Seen", "LintNames", "LintRefused", "Kept", "Relinted"]
# Built again in place, each for one of its proofs: a definition could have used its code, it notes something in the
# environment, it left out a module use that an earlier proof has too, a definition did so for a use of the proof,
# something wrote a file while proofs were open, and it read a cell that a proof before it writes.
AGAIN = {"Shared": ["kind_le"], "Recorded": ["first_note", "second_note"], "Uses": ["replays_lists"], "Dropped": ["uses_options"], "Writes": ["every proof"], "Order": ["every proof"],
         "Slot": ["reads_it"]}
MODULES += AGAIN


failed = []


def build(keep, every=None):
    """A build from scratch but for the recorded times when `keep`: what it left, and each module's children. With
    `every`, each proof has one: `all`, or `unanswered` where each gives its proof back."""
    if keep: shutil.copytree(times, f"{work}/times", dirs_exist_ok=True)
    shutil.rmtree(state, ignore_errors=True)
    cache = f"{os.environ['HOME']}/.cache/leap"
    for entry in os.listdir(cache):
        if entry != "toolchains": shutil.rmtree(f"{cache}/{entry}", ignore_errors=True)
    if keep: shutil.copytree(f"{work}/times", times)
    for journal in glob.glob(f"{project}/*.journal"): os.remove(journal)
    # One module at a time leaves build slots for the children.
    run = subprocess.run([f"{work}/bin/leap", "build", "--offline", *(["-j", "1"] if keep else [])], cwd=project,
                         env={**os.environ, **({"LEAP_TEST_PROOF_CHILDREN": every} if every else {})}, capture_output=True, text=True, timeout=300)
    rows = {r["module"]: r for r in map(json.loads, open(f"{state}/build/status.jsonl")) if "module" in r}
    messages = {m: open(p).read() if os.path.exists(p := f"{state}/build/Proofs.{m}.messages") else "" for m in MODULES}
    journal = {os.path.basename(p): open(p).read() for p in sorted(glob.glob(f"{project}/*.journal"))}
    result = {"exit": run.returncode, "journal": journal, **{f"messages of {m}": messages[m] for m in MODULES},
              **{f"artifact of {m}": rows[f"Proofs.{m}"].get("artifact") for m in MODULES}}
    log = open(f"{state}/build.log").read()
    for m, proofs in AGAIN.items():
        again = [p for p in proofs if f"{p} has to run in the module's process (" in log]
        # With the recorded times, the earlier proof can be taken over before what follows begins.
        if m in ("Uses", "Dropped", "Writes", "Order", "Slot") and keep and not every: continue
        # Proofs that come back run in source order, so `reads_it` reads what `sets` wrote.
        if m == "Slot" and every == "unanswered": continue
        if len(again) != bool(every or keep): failed.append(f"{m} built again for {again} (times {keep}, every {every})")
    outcomes = {m: tuple(map(int, found)) for m, *found in re.findall(r"^Proofs\.(\w+): proof children: answered=(\d+) again=(\d+) linted=(\d+)", log, re.M)}
    return result, {m: rows[f"Proofs.{m}"].get("proofChildren", 0) for m in MODULES}, run.stdout + run.stderr, outcomes


def leave_times():
    """The times of the module that fails, from a version of it that builds."""
    file = f"{project}/Proofs/Refused.lean"
    text = open(file).read()
    open(file, "w").write(re.sub(r"^  (decide|cheat)$", "  sorry", text, flags=re.M))
    subprocess.run([f"{work}/bin/leap", "build", "--offline"], cwd=project, capture_output=True, timeout=300)
    open(file, "w").write(text)


first, none, log, _ = build(False)
leave_times()
second, children, log2, _ = build(True)
third, all_children, _, outcomes = build(True, every="all")
fourth, _, _, given_back = build(True, every="unanswered")


def processes():
    """The build's processes in the project, but for the daemon that outlives builds."""
    found = []
    for pid in filter(str.isdigit, os.listdir("/proc")):
        try:
            if os.readlink(f"/proc/{pid}/cwd").startswith(project) and b"build-daemon" not in open(f"/proc/{pid}/cmdline", "rb").read():
                found.append(int(pid))
        except OSError:
            pass
    return found


def interrupted():
    """What is wrong after a build was interrupted while a module and its children ran."""
    with open(f"{project}/Proofs/Reverse.lean", "a") as f: f.write("\ntheorem added : True := trivial\n")
    run = subprocess.Popen([f"{work}/bin/leap", "build", "--offline", "-j", "1"], cwd=project, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           env={**os.environ, "LEAP_TEST_PROOF_CHILDREN": "all"})
    lanes = 0
    end = time.monotonic() + 60
    # The command, its build, the zygote and one lane: more are children.
    while run.poll() is None and lanes < 6 and time.monotonic() < end:
        lanes = max(lanes, len(processes()))
        time.sleep(0.01)
    if run.poll() is not None: return f"the build ended before children ran beside it ({lanes} processes)"
    run.send_signal(signal.SIGINT)
    run.wait(timeout=30)
    end = time.monotonic() + 5
    while processes() and time.monotonic() < end: time.sleep(0.05)
    if left := processes(): return f"processes after an interrupted build: {left}"
    again = subprocess.run([f"{work}/bin/leap", "build", "--offline", "Proofs.Reverse"], cwd=project, capture_output=True, text=True, timeout=300)
    if again.returncode: return f"the build after an interrupted one:\n{again.stdout}{again.stderr}"


def one_file():
    """What is wrong when `lean` checks one file: the first check leaves the times, and the next has children."""
    file = f"{project}/Proofs/Reverse.lean"
    text = open(file).read()
    shutil.rmtree(times)
    shutil.rmtree(f"{os.environ['HOME']}/.cache/leap/lane-slots", ignore_errors=True)
    seen, outputs = [], []
    for k in range(2):
        with open(file, "w") as f: f.write(f"{text}\ntheorem checked{k} : True := trivial\n")
        run = subprocess.Popen([f"{work}/bin/leap", "env", "lean", "Proofs/Reverse.lean"], cwd=project, stdout=open(f"{work}/check", "w"), stderr=subprocess.STDOUT,
                               env={**os.environ, "PATH": f"{work}/bin:{os.environ['PATH']}"})
        most = 0
        while run.poll() is None:
            most = max(most, len(processes()))
            time.sleep(0.005)
        seen.append(most)
        outputs.append((run.returncode, open(f"{work}/check").read()))
    open(file, "w").write(text)
    if outputs[0] != outputs[1]: return f"a file checked in place and with children:\n{outputs[0]}\n{outputs[1]}"
    if seen[1] <= seen[0]: return f"a file checked again had no children (processes: {seen})"


def one_module():
    """What is wrong when only an edited module is built, without a lane, and has to start again in place."""
    file = f"{project}/Proofs/Recorded.lean"
    text = open(file).read()
    seen = []
    for every in (None, "all"):
        shutil.rmtree(state, ignore_errors=True)
        for entry in os.listdir(cache := f"{os.environ['HOME']}/.cache/leap"):
            if entry != "toolchains": shutil.rmtree(f"{cache}/{entry}", ignore_errors=True)
        env = {k: v for k, v in os.environ.items() if k != "LEAP_TEST_PROOF_CHILDREN"}
        subprocess.run([f"{work}/bin/leap", "build", "--offline", "Proofs.Recorded"], cwd=project, env=env, capture_output=True, timeout=300)
        shutil.rmtree(times)
        with open(file, "w") as f: f.write(f"{text}\ntheorem edited : True := trivial\n")
        run = subprocess.run([f"{work}/bin/leap", "build", "--offline", "Proofs.Recorded"], cwd=project, capture_output=True, text=True, timeout=300,
                             env={**env, **({"LEAP_TEST_PROOF_CHILDREN": every} if every else {})})
        open(file, "w").write(text)
        rows = [r for r in map(json.loads, open(f"{state}/build/status.jsonl")) if r.get("module") == "Proofs.Recorded"]
        seen.append((run.returncode, [(r.get("artifact"), r.get("status")) for r in rows], open(f"{state}/build/Proofs.Recorded.messages").read()))
        again = "first_note has to run in the module's process (" in open(f"{state}/build.log").read() + run.stderr
        if again != bool(every): return f"an edited module was {'' if again else 'not '}built again with every={every}"
    if seen[0] != seen[1]: return f"an edited module in place and built again:\n{seen[0]}\n{seen[1]}"


failed += [f"{k}:\n--- in place\n{first[k]}\n--- with {what}\n{other[k]}" for what, other in (("children", second), ("every proof in a child", third), ("every proof given back", fourth))
          for k in first if first[k] != other[k]]
if any(none.values()): failed.append(f"a build without recorded times had children: {none}")
# These have children only when every proof has: their proofs are short or few, or they have errors.
RARE = ("HiddenAgain", "Nested", "Lines", "Locked", "Seen", "LintNames", "LintRefused")
# Written has none after it wrote a file, Promised none because a cell of an import has a promise, and Kept none because
# the environment has a cell.
NEVER = ("Written", "Promised", "Kept")
idle = [m for m in MODULES if m not in AGAIN and m not in NEVER and not (all_children if m in RARE else children)[m]]
if idle: failed.append(f"no children in {idle}:\n{log2}")
if "kernel" not in first["messages of Refused"] or "definitions so far: 2" not in first["messages of Readers"]:
    failed.append(f"unexpected messages:\n{log}")
if any(built[m] for built in (children, all_children) for m in NEVER): failed.append(f"children in one of {NEVER}")
# Every child answers, but for the one that ends its process, the one that asks the kernel, those that read on in a file or
# change a cell or a lock of the module, and the proofs in Outside that write a cell.
for m in MODULES:
    if m in AGAIN: continue
    answered, again, _ = outcomes[m]
    crashed = int(m in ("Crash", "Waiting", "Lines", "Locked", "Relinted"))
    if m != "Outside" and (again != crashed or answered != all_children[m] - crashed): failed.append(f"{m}: {answered} of {all_children[m]} children answered, {again} proofs ran again")
    if given_back[m][0]: failed.append(f"{m}: {given_back[m][0]} children answered that were to give their proofs back")
if wrong := interrupted(): failed.append(wrong)
if wrong := one_file(): failed.append(wrong)
if wrong := one_module(): failed.append(wrong)
print("children:", children, "at most:", all_children, "outcomes:", outcomes)
if failed: sys.exit("\n\n".join(failed))
PY
echo "proof children agree with proofs in place"
