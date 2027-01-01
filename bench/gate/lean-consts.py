#!/usr/bin/env python3
"""bench/gate/lean-consts.py: verify that Lean constant names referenced in leap's Rust code exist in the
target Lean toolchain (`leap/lean-meta/lean-toolchain`).

Catches cross-version merges and typos where Rust code builds or matches a Lean constant (such as
`Nat.hasNotBit` vs Lean 4.38's `Lean.HasNotBit`, or `Grind.nestedProof` vs `Lean.Grind.nestedProof`)
that does not exist in the toolchain the branch targets.

Usage:
  bench/gate/lean-consts.py [--require-installed] [--worktree] [REV]

Reads non-test `.rs` files under `leap/src`, `leap/lean-rt/src`, and `leap/lean-native/src` at `REV`
(default `HEAD`, or the working tree with `--worktree`), extracts Lean constant names from constant-building
and name-interning call sites, and checks them against `Init`, `Std`, `Lean`, and `Lake` (including private
declarations) via the installed stock toolchain's `lean --run`.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOTS = ("leap/src", "leap/lean-rt/src", "leap/lean-native/src")
TOOLCHAIN_FILE = "leap/lean-meta/lean-toolchain"
SYM_NAMES_FILE = "leap/src/elab/sym/names.rs"

# Direct constant-constructing helpers whose first string argument is always a Lean constant name.
DIRECT_CONST_FNS = (
    "mk_const_app",
    "const_app",
    "capp",
    "cnst_app",
    "app_opt_m",
    "mk_app_m",
    "app_named",
    "cnst_named",
    "cnst0",
    "cid",
    "mk_ext",
    "explicit",
)
# Omega proof-building helpers (`omega_tac.rs`'s `oname`): try `Lean.Omega.{s}`, `Lean.Omega.Constraint.{s}`, `{s}`.
OMEGA_CONST_FNS = ("oapp", "oapp_l", "oc")

PAT_DIRECT = re.compile(rf'(?:\.|::|\b)(?:{"|".join(DIRECT_CONST_FNS)})\s*\(\s*"([^"]+)"')
PAT_OMEGA = re.compile(rf'(?:\.|::|\b)(?:{"|".join(OMEGA_CONST_FNS)})\s*\(\s*"([^"]+)"')
# Name-interning calls with dotted Lean-looking names (avoids local binder names like `"x"` or `"h"`).
PAT_DOTTED_NAME = re.compile(
    r'(?:\bm\.n|\bnames\.of|\bself\.n)\s*\(\s*"((?:[A-Z][A-Za-z0-9_\']*|_private)\.[A-Za-z0-9_.\']+)"'
)
# `names!` macro entries in `leap/src/elab/sym/names.rs`.
PAT_SYM_NAME = re.compile(r'^\s*[a-z0-9_]+\s*=\s*"([A-Z][A-Za-z0-9_.]*)"\s*,', re.M)

# Dotted names passed to `m.n`/`names.of`/`self.n` that are intentionally not Lean constants or modules.
# Every entry must stay referenced in the scanned sources (stale entries fail the check).
NON_CONST_NAMES: dict[str, str] = {
    "Lean.Parser.Term": "namespace name used in builtin_term.rs",
    "Lean.Parser.Term.havePatDecl": "syntax kind (non-constant parser node) in tactic.rs",
    "Nat.compare_eq_eq.mp": "dotted syntax identifier for Pre::Decl(Nat.compare_eq_eq, [mp]) in deriving.rs",
    "Tactic.unsolvedGoals": "ErrorName tag in recover.rs",
    "WellFounded.Nat.Fix": "upstream Lean typo in Lean/Meta/Tactic/FunInd.lean:866, matched in fun_ind.rs",
    "_private.Lean.Meta.Tactic.SplitIf": "private module name prefix in split.rs",
}

LEAN_CHECKER_SRC = """import Lean
open Lean in
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[
    { module := `Init, importAll := true },
    { module := `Std, importAll := true },
    { module := `Lean, importAll := true },
    { module := `Lake, importAll := true }
  ] {} (loadExts := false)
  let modSet : NameHashSet := env.header.moduleNames.foldl (fun s m => s.insert m) {}
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let n := (s.splitOn ".").foldl (fun acc p =>
      match p.toNat? with
      | some k => Name.mkNum acc k
      | none => Name.mkStr acc p) Name.anonymous
    if !env.contains n && !modSet.contains n then
      IO.println s
"""


@dataclass(frozen=True)
class Site:
    path: str
    line: int
    raw: str
    candidates: tuple[str, ...]


def is_tracked_rs(path: str) -> bool:
    return (
        path.endswith(".rs")
        and any(path.startswith(root + "/") for root in ROOTS)
        and not path.endswith("_tests.rs")
        and "/tests/" not in path
    )


def _skip_rust_literal(src: str, i: int) -> int | None:
    """If `src[i:]` starts a Rust string, raw string, byte string, or char literal, return the index after it."""
    n = len(src)
    ch = src[i]
    # Raw string (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`).
    if ch in ("r", "b", "c") and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
        j = i
        if ch in ("b", "c") and j + 1 < n and src[j + 1] == "r":
            j += 2
        elif ch == "r":
            j += 1
        elif ch in ("b", "c") and j + 1 < n and src[j + 1] == '"':
            j += 2
            while j < n:
                if src[j] == "\\":
                    j += 2
                elif src[j] == '"':
                    return j + 1
                else:
                    j += 1
            return n
        elif ch == "b" and j + 1 < n and src[j + 1] == "'":
            j += 2
            if j < n and src[j] == "\\":
                j += 2
                while j < n and src[j] != "'":
                    j += 1
                return min(n, j + 1)
            if j + 1 < n and src[j + 1] == "'":
                return j + 2
            return None
        else:
            return None
        hashes = 0
        while j < n and src[j] == "#":
            hashes += 1
            j += 1
        if j < n and src[j] == '"':
            close = '"' + "#" * hashes
            end = src.find(close, j + 1)
            return n if end == -1 else end + len(close)
        return None
    if ch == '"':
        j = i + 1
        while j < n:
            if src[j] == "\\":
                j += 2
            elif src[j] == '"':
                return j + 1
            else:
                j += 1
        return n
    # Char literal (`'a'`, `'\''`, `'\u{...}'`), avoiding lifetimes (`'a`, `'static`).
    if ch == "'" and i + 2 < n:
        if src[i + 1] == "\\":
            j = i + 2
            while j < n and src[j] != "'" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "'":
                return j + 1
        elif src[i + 1] != "'" and src[i + 2] == "'":
            return i + 3
    return None


def strip_comments_and_cfg_tests(src: str) -> str:
    """Replace Rust comments and `#[cfg(test)]` items with spaces/newlines while preserving line numbers."""
    n = len(src)
    out = list(src)

    def blank(a: int, b: int) -> None:
        for idx in range(a, b):
            if out[idx] != "\n":
                out[idx] = " "

    # First pass: blank line and block comments (respecting string/raw-string/char literals).
    i = 0
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            blank(start, i)
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            blank(start, i)
        elif (lit_end := _skip_rust_literal(src, i)) is not None:
            i = lit_end
        else:
            i += 1

    cleaned = "".join(out)

    # Second pass: blank every `#[cfg(test)]` item (`{ ... }` block or `;`-terminated item).
    cfg_re = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")
    pos = 0
    while True:
        m = cfg_re.search(cleaned, pos)
        if not m:
            break
        start = m.start()
        j = m.end()
        # Skip subsequent attributes (`#[...]`) before the item body.
        while j < n:
            while j < n and cleaned[j].isspace():
                j += 1
            if j < n and cleaned[j] == "#":
                k = j + 1
                while k < n and cleaned[k].isspace():
                    k += 1
                if k < n and cleaned[k] == "[":
                    depth = 1
                    k += 1
                    while k < n and depth > 0:
                        if (lit_end := _skip_rust_literal(cleaned, k)) is not None:
                            k = lit_end
                            continue
                        if cleaned[k] == "[":
                            depth += 1
                        elif cleaned[k] == "]":
                            depth -= 1
                        k += 1
                    j = k
                    continue
            break
        # Scan to the matching `{ ... }` or terminating `;`.
        depth = 0
        saw_brace = False
        while j < n:
            if (lit_end := _skip_rust_literal(cleaned, j)) is not None:
                j = lit_end
                continue
            ch = cleaned[j]
            if ch == "{":
                depth += 1
                saw_brace = True
            elif ch == "}":
                depth -= 1
                if saw_brace and depth == 0:
                    j += 1
                    break
            elif ch == ";" and not saw_brace:
                j += 1
                break
            j += 1
        blank(start, j)
        pos = j

    return "".join(out)


def extract_sites(path: str, src: str) -> list[Site]:
    """Extract constant-name reference sites from one Rust source file."""
    cleaned = strip_comments_and_cfg_tests(src)
    sites: list[Site] = []

    def add(offset: int, raw: str, candidates: tuple[str, ...]) -> None:
        if raw.startswith(("Leap.", "LeapMeta.")):
            return
        line = cleaned.count("\n", 0, offset) + 1
        sites.append(Site(path=path, line=line, raw=raw, candidates=candidates))

    for m in PAT_DIRECT.finditer(cleaned):
        raw = m.group(1)
        add(m.start(), raw, (raw,))
    for m in PAT_OMEGA.finditer(cleaned):
        raw = m.group(1)
        add(m.start(), raw, (f"Lean.Omega.{raw}", f"Lean.Omega.Constraint.{raw}", raw))
    for m in PAT_DOTTED_NAME.finditer(cleaned):
        raw = m.group(1)
        add(m.start(), raw, (raw,))
    if path == SYM_NAMES_FILE:
        for m in PAT_SYM_NAME.finditer(cleaned):
            raw = m.group(1)
            add(m.start(), raw, (raw,))
    return sites


def repo_root(cwd: Path | None = None) -> Path:
    out = subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], cwd=cwd, text=True
    ).strip()
    return Path(out)


def read_sources_git(rev: str, cwd: Path) -> tuple[str, dict[str, str]]:
    toolchain = subprocess.check_output(
        ["git", "show", f"{rev}:{TOOLCHAIN_FILE}"], cwd=cwd, text=True
    ).strip()
    paths = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", rev, "--", *ROOTS], cwd=cwd, text=True
    ).splitlines()
    tracked = [p for p in paths if is_tracked_rs(p)]
    if not tracked:
        return toolchain, {}
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=cwd,
        input="".join(f"{rev}:{p}\n" for p in tracked).encode("utf-8"),
        stdout=subprocess.PIPE,
        check=True,
    )
    buf = proc.stdout
    pos = 0
    blobs: dict[str, str] = {}
    for p in tracked:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("utf-8")
        pos = nl + 1
        parts = header.split()
        if len(parts) >= 3 and parts[1] == "blob":
            size = int(parts[2])
            blobs[p] = buf[pos : pos + size].decode("utf-8", errors="replace")
            pos += size + 1
    return toolchain, blobs


def read_sources_worktree(root: Path) -> tuple[str, dict[str, str]]:
    toolchain = (root / TOOLCHAIN_FILE).read_text(encoding="utf-8").strip()
    blobs: dict[str, str] = {}
    for sub in ROOTS:
        base = root / sub
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.rs")):
            rel = p.relative_to(root).as_posix()
            if is_tracked_rs(rel):
                blobs[rel] = p.read_text(encoding="utf-8", errors="replace")
    return toolchain, blobs


def elan_toolchain_dir(toolchain_str: str) -> Path | None:
    tc = toolchain_str.strip()
    if not tc:
        return None
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    dir_name = tc.replace("/", "--").replace(":", "---")
    candidate = elan_home / "toolchains" / dir_name
    return candidate if candidate.is_dir() else None


def query_missing_in_toolchain(tc_dir: Path, names: list[str]) -> set[str]:
    if not names:
        return set()
    lean_bin = tc_dir / "bin" / "lean"
    env = dict(os.environ)
    env["LEAN_SYSROOT"] = str(tc_dir)
    env["PATH"] = f"{tc_dir / 'bin'}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(LEAN_CHECKER_SRC)
        script_path = Path(tf.name)
    try:
        res = subprocess.run(
            [str(lean_bin), "--run", str(script_path)],
            input="\n".join(names) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
        )
    finally:
        script_path.unlink(missing_ok=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"{lean_bin} --run exited {res.returncode}:\n{res.stderr.strip()}"
        )
    return {line.strip() for line in res.stdout.splitlines() if line.strip()}


def check_sites(
    sites: list[Site],
    missing_names: set[str],
    allowlist: dict[str, str] = NON_CONST_NAMES,
) -> tuple[list[Site], list[str]]:
    """Return `(unresolved_sites, stale_allowlist_entries)`."""
    referenced_raws = {s.raw for s in sites}
    stale = sorted(name for name in allowlist if name not in referenced_raws)
    unresolved: list[Site] = []
    for site in sites:
        if site.raw in allowlist:
            continue
        if all(cand in missing_names for cand in site.candidates):
            unresolved.append(site)
    return unresolved, stale


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rev", nargs="?", default="HEAD", help="Git revision to inspect (default: HEAD)")
    parser.add_argument("--worktree", action="store_true", help="Inspect working tree instead of git revision")
    parser.add_argument(
        "--require-installed",
        action="store_true",
        help="Fail if the commit's stock Lean toolchain is not installed under ELAN_HOME",
    )
    args = parser.parse_args(argv)

    root = repo_root()
    if args.worktree:
        toolchain, blobs = read_sources_worktree(root)
    else:
        toolchain, blobs = read_sources_git(args.rev, root)

    tc_dir = elan_toolchain_dir(toolchain)
    if tc_dir is None:
        msg = f"lean-consts: stock Lean toolchain '{toolchain}' is not installed under ELAN_HOME"
        if args.require_installed:
            print(msg, file=sys.stderr)
            return 1
        print(f"{msg}; skipping check", file=sys.stderr)
        return 0

    sites: list[Site] = []
    for path in sorted(blobs):
        sites.extend(extract_sites(path, blobs[path]))

    all_candidates = sorted({c for s in sites for c in s.candidates if s.raw not in NON_CONST_NAMES})
    missing_names = query_missing_in_toolchain(tc_dir, all_candidates)
    unresolved, stale = check_sites(sites, missing_names)

    if unresolved:
        print(
            f"lean-consts: {len(unresolved)} Rust reference(s) to Lean constants missing from '{toolchain}':",
            file=sys.stderr,
        )
        for s in sorted(unresolved, key=lambda x: (x.raw, x.path, x.line)):
            print(f"  {s.path}:{s.line}: {s.raw}", file=sys.stderr)
    if stale:
        print(
            f"lean-consts: {len(stale)} stale entry(ies) in NON_CONST_NAMES (remove them):",
            file=sys.stderr,
        )
        for name in stale:
            print(f"  {name}", file=sys.stderr)
    return 1 if (unresolved or stale) else 0


if __name__ == "__main__":
    sys.exit(main())
