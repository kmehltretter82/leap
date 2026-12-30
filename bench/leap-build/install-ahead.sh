#!/usr/bin/env bash
# While an edited module runs in its lane, the base process already installs the cached modules that only the waiting root
# imports: it opens their artifacts before the edited module is done.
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
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} LEAN_ELAN HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/proj/Proj"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work" <<'PY'
import ctypes, os, select, struct, subprocess, sys, time
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj, started, go = work / "proj", work / "started", work / "go"
siblings = range(1, 4)
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\n')
for i in siblings:
    (proj / f"Proj/M{i}.lean").write_text(f"def m{i} := {i}\n" + "".join(f"theorem t{i}_{j} : m{i} + {j} = {i} + {j} := rfl\n" for j in range(1000)))
(proj / "Proj.lean").write_text("import Proj.M0\n" + "".join(f"import Proj.M{i}\n" for i in siblings) + "theorem all : m0 + m1 = m1 + m0 := Nat.add_comm ..\n")

def edit(value, waits):
    text = f"import Lean\ndef m0 : Nat := {value}\n"
    if waits:
        text += f"""run_cmd do
  IO.FS.writeFile "{started}" ""
  for _ in [0:6000] do
    if ← System.FilePath.pathExists "{go}" then return
    IO.sleep 20
  throwError "nothing let this module go on"
"""
    (proj / "Proj/M0.lean").write_text(text)

def start(*targets):
    return subprocess.Popen(["leap", "build", "--offline", "-j", "2", *targets], executable=leap, cwd=proj,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

def finish(build):
    try: out = build.communicate(timeout=300)[0]
    except subprocess.TimeoutExpired:
        build.kill()
        raise
    assert build.returncode == 0, out
    return out

def artifacts():
    """The files of the cached siblings' artifacts, by module, in the user's cache and in the project."""
    lines = (proj / ".lake/leap/set/modules.txt").read_text().splitlines()
    hashes = {m: h for m, h in (line.split() for line in lines) if m in {f"Proj.M{i}" for i in siblings}}
    assert len(hashes) == len(siblings), hashes
    roots = (proj / ".lake/leap", work / "home/.cache/leap")
    found = {m: [f for root in roots for f in root.rglob(f"{h}.oleap")] for m, h in hashes.items()}
    assert all(found.values()), found
    return found

IN_OPEN = 0x20

class Opened:
    """The modules with a file, of `files` by module, that a process opens from now on, by any of its links."""
    def __init__(self, files):
        libc = ctypes.CDLL(None, use_errno=True)
        self.fd, self.watches, self.modules = libc.inotify_init1(os.O_NONBLOCK), {}, set()
        assert self.fd >= 0, os.strerror(ctypes.get_errno())
        for module, paths in files.items():
            for path in paths:
                watch = libc.inotify_add_watch(self.fd, os.fsencode(path), IN_OPEN)
                assert watch >= 0, os.strerror(ctypes.get_errno())
                self.watches[watch] = module

    def wait(self, seconds):
        if not select.select([self.fd], [], [], seconds)[0]: return
        events, at = os.read(self.fd, 1 << 16), 0
        while at < len(events):
            watch, mask, _, length = struct.unpack_from("iIII", events, at)
            at += 16 + length
            # A watched file that is removed sends an event too.
            if mask & IN_OPEN and watch in self.watches: self.modules.add(self.watches[watch])

edit(0, False)
finish(start())
opened = Opened(artifacts())
edit(1, True)
build = start()
begun = time.monotonic()
try:
    # Without the installation, nothing opens them until the edited module is let go, however long this waits.
    while not started.exists() or len(opened.modules) < len(siblings):
        assert build.poll() is None, "the build ended while the edited module waited"
        assert time.monotonic() - begun < 90, f"opened while the edited module {'waited' if started.exists() else 'had not begun'}: {sorted(opened.modules) or 'nothing'}"
        opened.wait(0.2)
finally:
    go.write_text("")
    out = finish(build)
assert f"{len(siblings)} modules cached, 2 built" in out, out
print(f"install-ahead: {' '.join(sorted(opened.modules))} opened before the edited module was let go")
PY
echo "install-ahead: ok"
