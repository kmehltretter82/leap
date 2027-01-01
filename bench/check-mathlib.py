#!/usr/bin/env python3
"""Check this maintenance branch and a prepared Mathlib checkout without updating either."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
META = ROOT / "leap/lean-meta"
VERSION = "4.34.1"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def check_repo(path, revision):
    if not (path / ".git").exists() or git(path, "rev-parse", "HEAD") != revision:
        raise SystemExit(f"{path} must be a checkout of {revision}")
    if git(path, "status", "--porcelain", "--untracked-files=normal"):
        raise SystemExit(f"{path} has local changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Mathlib checkout including its pinned dependencies")
    parser.add_argument("--build", action="store_true", help="also build and check Mathlib with this branch's Leap")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    check_repo(mathlib, MATHLIB)
    for project in (META, mathlib):
        if (project / "lean-toolchain").read_text().strip() != f"leanprover/lean4:v{VERSION}":
            raise SystemExit(f"{project} must target Lean {VERSION}")
    rows = [line.split()[:2] for line in (META / "lean-patches.tsv").read_text().splitlines()
            if line and not line.startswith("#")]
    if rows != [[VERSION, LEAN]]:
        raise SystemExit(f"expected only Lean {VERSION} at {LEAN} in lean-patches.tsv")
    manifest = json.loads((mathlib / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        check_repo(mathlib / manifest["packagesDir"] / pkg["name"], pkg["rev"])
    print(f"Pins match Lean {VERSION}, Mathlib {MATHLIB} and {len(manifest['packages'])} dependencies.", flush=True)
    if args.build:
        version = subprocess.check_output(["leap", "--version"], cwd=mathlib, text=True).strip()
        commit = git(ROOT, "rev-parse", "--short=10", "HEAD")
        if f"({commit}, Lean {VERSION}," not in version:
            raise SystemExit(f"expected Leap from {commit} for Lean {VERSION}, found {version}")
        subprocess.run(["leap", "build", "--offline", "--no-olean", "+Mathlib"], cwd=mathlib, check=True)
        subprocess.run(["leap", "lean", "Mathlib.lean"], cwd=mathlib, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        raise SystemExit(e.returncode) from None
    except OSError as e:
        raise SystemExit(str(e)) from None
