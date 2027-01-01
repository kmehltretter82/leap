#!/usr/bin/env python3
"""Strict repeatable check for native Lean executables against stock Lake.

Builds and runs executables from Lean's `tests/compile`, `tests/compile_bench`,
`lean-bench` (`kind = "lake-exe"`), and project manifests (`--project-manifest`),
verifying that each runnable program builds into a native executable (no
`LEAPEXE1` launcher trailer) and matches stock Lean (and independent expected
outputs / oracles when provided) across every round on:
- exact termination (exit code or terminating signal; timeouts always fail),
- raw `stdout` bytes (with optional, narrow masking of `measurement: <k> <n> s`
  timing lines to `measurement: <k> ...` when comparing stock vs leap; when
  comparing against upstream `.out.expected`, byte-size lines `measurement: <k>
  <n> B` are also normalized while remaining exact between stock and leap),
- raw `stderr` bytes, and
- workspace file effects (created, modified, and deleted paths, types, symlink
  targets, and SHA-256 digests under the per-round run directory; file modes
  and side effects outside the run directory are not observed by design).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path
from typing import Any

LAUNCHER_MAGIC = b"LEAPEXE1"
WARN_RE = re.compile(r"warning:.*using the launcher because (.+)")
MEASUREMENT_LINE_RE = re.compile(
    rb"^(measurement: \S+ )(?:[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)( s)(\r?\n)?$"
)
EXPECTED_MEASUREMENT_LINE_RE = re.compile(
    rb"^(measurement: \S+ )(?:[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)(?: s| B)(\r?\n)?$"
)
SUPPORTED_INIT_ENV_KEYS = (
    "LEAN_STACK_SIZE_KB",
    "LEAN_ABORT_ON_NONLINEAR",
    "LEAN_BACKTRACE",
    "LEAN_ABORT_ON_PANIC",
)


@dataclass(frozen=True)
class CmdResult:
    rc: int | None
    timed_out: bool
    stdout: bytes
    stderr: bytes
    elapsed_s: float


def is_launcher(exe: Path) -> bool:
    if not exe.is_file():
        return False
    size = exe.stat().st_size
    if size < len(LAUNCHER_MAGIC):
        return False
    with exe.open("rb") as f:
        f.seek(size - len(LAUNCHER_MAGIC))
        return f.read(len(LAUNCHER_MAGIC)) == LAUNCHER_MAGIC


def normalize_stdout_bytes(
    data: bytes,
    allow_measurement_lines: bool,
    for_expected: bool = False,
) -> tuple[bytes, int]:
    """Compare raw stdout bytes, masking only `measurement: <name> <number> s` lines (plus `B` for `.out.expected`)."""
    if not allow_measurement_lines:
        return data, 0
    pat = EXPECTED_MEASUREMENT_LINE_RE if for_expected else MEASUREMENT_LINE_RE
    out: list[bytes] = []
    masked = 0
    for line in data.splitlines(keepends=True):
        m = pat.match(line)
        if m:
            prefix, eol = m.group(1), m.group(m.lastindex) if m.lastindex and m.group(m.lastindex) in (b"\n", b"\r\n") else b""
            out.append(prefix + b"..." + eol)
            masked += 1
        else:
            out.append(line)
    return b"".join(out), masked


def preview_bytes(data: bytes, limit: int = 200) -> str:
    head = data[:limit]
    return head.decode("utf-8", errors="backslashreplace")


def extract_fallback_reason(log: str) -> str | None:
    m = WARN_RE.search(log)
    return m.group(1).strip() if m else None


def check_exit(stock: CmdResult, leap: CmdResult, expected_exit: str) -> tuple[bool, str | None]:
    """Verify exact termination parity; timeouts and differing nonzero exits never match."""
    if stock.timed_out and leap.timed_out:
        return False, "both_timed_out"
    if stock.timed_out:
        return False, "stock_timed_out"
    if leap.timed_out:
        return False, "leap_timed_out"
    if stock.rc is None or leap.rc is None:
        return False, "missing_exit_code"
    if stock.rc != leap.rc:
        return False, f"exit_mismatch(stock={stock.rc},leap={leap.rc})"
    if expected_exit == "0":
        if stock.rc != 0:
            return False, f"unexpected_nonzero_exit({stock.rc})"
        return True, None
    if expected_exit == "nonzero":
        if stock.rc == 0:
            return False, "unexpected_zero_exit"
        return True, None
    try:
        want = int(expected_exit)
    except ValueError:
        return False, f"invalid_expected_exit({expected_exit})"
    if stock.rc != want:
        return False, f"unexpected_exit(got={stock.rc},expected={want})"
    return True, None


def snapshot_tree(root: Path, exclude_top: frozenset[str] = frozenset({".lake"})) -> dict[str, tuple[str, str]]:
    """Capture a deterministic map of relative path -> (kind, digest_or_target) under `root`."""
    snap: dict[str, tuple[str, str]] = {}
    for dirpath, dirnames, filenames in os.walk(root, topdown=True, followlinks=False):
        rel_dir = Path(dirpath).relative_to(root)
        if rel_dir == Path("."):
            dirnames[:] = [d for d in sorted(dirnames) if d not in exclude_top]
        else:
            dirnames.sort()
        filenames.sort()
        for d in dirnames:
            p = Path(dirpath) / d
            rel = str(p.relative_to(root))
            if p.is_symlink():
                snap[rel] = ("symlink", os.readlink(p))
            else:
                snap[rel] = ("dir", "")
        for fn in filenames:
            p = Path(dirpath) / fn
            rel = str(p.relative_to(root))
            if p.is_symlink():
                snap[rel] = ("symlink", os.readlink(p))
            elif p.is_file():
                h = hashlib.sha256()
                with p.open("rb") as f:
                    for chunk in iter(lambda: f.read(65536), b""):
                        h.update(chunk)
                snap[rel] = ("file", h.hexdigest())
            else:
                snap[rel] = ("other", "")
    return snap


def diff_snapshots(
    before: dict[str, tuple[str, str]],
    after: dict[str, tuple[str, str]],
) -> dict[str, Any]:
    created = {k: list(after[k]) for k in sorted(after) if k not in before}
    deleted = [k for k in sorted(before) if k not in after]
    modified = {k: list(after[k]) for k in sorted(after) if k in before and after[k] != before[k]}
    return {"created": created, "deleted": deleted, "modified": modified}


def stage_run_dir(src_dir: Path, dst_dir: Path) -> None:
    """Create a fresh run directory from `src_dir`, omitting `.lake`."""
    if dst_dir.exists():
        shutil.rmtree(dst_dir)
    shutil.copytree(
        src_dir,
        dst_dir,
        symlinks=True,
        ignore=lambda d, names: [".lake"] if Path(d) == src_dir and ".lake" in names else [],
    )


def row_passed(row: dict[str, Any], require_native: bool = True) -> bool:
    if row.get("skipped"):
        return True
    if row.get("parse_err"):
        return False
    if row.get("stock_build_timed_out") or row.get("leap_build_timed_out"):
        return False
    if row.get("stock_build_rc") != 0 or row.get("leap_build_rc") != 0:
        return False
    if not row.get("stock_exists") or not row.get("leap_exists"):
        return False
    if require_native and not row.get("leap_native"):
        return False
    if row.get("stock_timed_out") or row.get("leap_timed_out"):
        return False
    return (
        bool(row.get("exit_match"))
        and bool(row.get("stdout_match"))
        and bool(row.get("stderr_match"))
        and bool(row.get("files_match", True))
        and bool(row.get("deterministic", True))
        and bool(row.get("expected_match", True))
        and bool(row.get("oracle_match", True))
    )


def run_cmd(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    timeout: int = 300,
    merge_stderr: bool = False,
) -> CmdResult:
    t0 = time.monotonic()
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT if merge_stderr else subprocess.PIPE,
            timeout=timeout,
        )
        return CmdResult(
            rc=p.returncode,
            timed_out=False,
            stdout=p.stdout,
            stderr=b"" if merge_stderr else p.stderr,
            elapsed_s=time.monotonic() - t0,
        )
    except subprocess.TimeoutExpired as e:
        out = e.stdout if isinstance(e.stdout, bytes) else (e.stdout.encode("utf-8", "replace") if isinstance(e.stdout, str) else b"")
        err = b"" if merge_stderr else (e.stderr if isinstance(e.stderr, bytes) else (e.stderr.encode("utf-8", "replace") if isinstance(e.stderr, str) else b""))
        return CmdResult(
            rc=None,
            timed_out=True,
            stdout=out,
            stderr=err,
            elapsed_s=time.monotonic() - t0,
        )


def base_env(home: Path, elan_home: Path, extra: dict[str, str] | None = None) -> dict[str, str]:
    env = {
        "HOME": str(home),
        "ELAN_HOME": str(elan_home),
        "PATH": f"{elan_home / 'bin'}:/usr/local/bin:/usr/bin:/bin",
        "LC_ALL": "C.UTF-8",
        "LAKE_NO_CACHE": "1",
        "LAKE_ARTIFACT_CACHE": "false",
    }
    if extra:
        env.update(extra)
    return env


def parse_init_sh(init_sh: Path, bench_mode: bool = False) -> dict[str, Any]:
    """Source a Lean test `.init.sh` in bash and extract TEST_ARGS, TEST_EXIT, and supported env vars.

    Fails with `parse_err` if the script fails, sets unsupported `TEST_LEAN_ARGS` / `TEST_LEANC_ARGS`,
    or exports environment variables outside `SUPPORTED_INIT_ENV_KEYS`.
    """
    if not init_sh.is_file():
        return {"args": [], "exit": "0", "env": {}, "lean_args": [], "leanc_args": []}
    supported_json = json.dumps(list(SUPPORTED_INIT_ENV_KEYS))
    script = f"""
set -euo pipefail
_BEFORE_ENV=$(python3 -c 'import json, os; print(json.dumps(dict(os.environ)))')
set_stack_size_to_maximum() {{ :; }}
TEST_ARGS=()
TEST_LEAN_ARGS=()
TEST_LEANC_ARGS=()
TEST_EXIT=0
TEST_BENCH={'1' if bench_mode else ''}
source {json.dumps(str(init_sh))}
export _TEST_EXIT="$TEST_EXIT"
export _BEFORE_ENV
python3 -c '
import json, os, sys
sep1 = sys.argv.index("--SEP1--")
sep2 = sys.argv.index("--SEP2--")
args = sys.argv[1:sep1]
lean_args = sys.argv[sep1+1:sep2]
leanc_args = sys.argv[sep2+1:]
supported = set({supported_json})
before = json.loads(os.environ["_BEFORE_ENV"])
after = dict(os.environ)
ignored = {{"_BEFORE_ENV", "_TEST_EXIT", "_", "SHLVL", "PWD", "OLDPWD"}}
changed_env = {{
    k: v for k, v in after.items()
    if k not in ignored and before.get(k) != v
}}
unsupported_env = sorted(k for k in changed_env if k not in supported)
errs = []
if lean_args:
    errs.append(f"unsupported TEST_LEAN_ARGS={{lean_args!r}}")
if leanc_args:
    errs.append(f"unsupported TEST_LEANC_ARGS={{leanc_args!r}}")
if unsupported_env:
    errs.append(f"unsupported exported env vars={{unsupported_env!r}}")
out = {{
    "args": args,
    "lean_args": lean_args,
    "leanc_args": leanc_args,
    "exit": os.environ.get("_TEST_EXIT", "0"),
    "env": {{k: changed_env[k] for k in sorted(supported) if k in changed_env}},
}}
if errs:
    out["parse_err"] = "; ".join(errs)
print(json.dumps(out))
' "${{TEST_ARGS[@]}}" "--SEP1--" "${{TEST_LEAN_ARGS[@]}}" "--SEP2--" "${{TEST_LEANC_ARGS[@]}}"
"""
    p = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
    if p.returncode != 0:
        return {"args": [], "exit": "0", "env": {}, "lean_args": [], "leanc_args": [], "parse_err": p.stderr.strip() or f"exit {p.returncode}"}
    return json.loads(p.stdout.strip())


def evaluate_rounds(
    stock_rounds: list[tuple[CmdResult, dict[str, Any]]],
    leap_rounds: list[tuple[CmdResult, dict[str, Any]]],
    expected_exit: str,
    allow_measurement_lines: bool,
    check_file_effects: bool,
    expected_out: bytes | None = None,
    stock_merged_rounds: list[bytes | None] | None = None,
    leap_merged_rounds: list[bytes | None] | None = None,
    mismatch_dir: Path | None = None,
    prog_name: str = "",
) -> dict[str, Any]:
    """Check every round on exit/signal, raw stdout, raw stderr, expected output, file effects, and determinism."""
    assert len(stock_rounds) == len(leap_rounds) and len(stock_rounds) > 0
    exit_match = True
    stdout_match = True
    stderr_match = True
    files_match = True
    expected_match = True
    deterministic = True
    stock_timed_out = False
    leap_timed_out = False
    masked_total = 0
    round_reports: list[dict[str, Any]] = []
    first_stock_sig: tuple[int | None, bytes, bytes, str] | None = None
    first_leap_sig: tuple[int | None, bytes, bytes, str] | None = None

    for idx, ((sr, s_delta), (lr, l_delta)) in enumerate(zip(stock_rounds, leap_rounds)):
        stock_timed_out = stock_timed_out or sr.timed_out
        leap_timed_out = leap_timed_out or lr.timed_out
        e_ok, e_reason = check_exit(sr, lr, expected_exit)
        s_norm, s_masked = normalize_stdout_bytes(sr.stdout, allow_measurement_lines)
        l_norm, l_masked = normalize_stdout_bytes(lr.stdout, allow_measurement_lines)
        masked_total += s_masked + l_masked
        out_ok = s_norm == l_norm
        err_ok = sr.stderr == lr.stderr
        f_ok = (s_delta == l_delta) if check_file_effects else True

        if expected_out is not None:
            sm = stock_merged_rounds[idx] if stock_merged_rounds and idx < len(stock_merged_rounds) else None
            lm = leap_merged_rounds[idx] if leap_merged_rounds and idx < len(leap_merged_rounds) else None
            s_comb = normalize_stdout_bytes(sm if sm is not None else (sr.stdout + sr.stderr), allow_measurement_lines, for_expected=True)[0]
            l_comb = normalize_stdout_bytes(lm if lm is not None else (lr.stdout + lr.stderr), allow_measurement_lines, for_expected=True)[0]
            exp_ok = (s_comb == expected_out) and (l_comb == expected_out)
        else:
            exp_ok = True

        s_sig = (sr.rc, s_norm, sr.stderr, json.dumps(s_delta, sort_keys=True) if check_file_effects else "")
        l_sig = (lr.rc, l_norm, lr.stderr, json.dumps(l_delta, sort_keys=True) if check_file_effects else "")
        if first_stock_sig is None:
            first_stock_sig = s_sig
            first_leap_sig = l_sig
        else:
            if s_sig != first_stock_sig or l_sig != first_leap_sig:
                deterministic = False

        exit_match = exit_match and e_ok
        stdout_match = stdout_match and out_ok
        stderr_match = stderr_match and err_ok
        files_match = files_match and f_ok
        expected_match = expected_match and exp_ok

        rep: dict[str, Any] = {
            "round": idx,
            "stock_rc": sr.rc,
            "leap_rc": lr.rc,
            "stock_timed_out": sr.timed_out,
            "leap_timed_out": lr.timed_out,
            "stock_s": round(sr.elapsed_s, 4),
            "leap_s": round(lr.elapsed_s, 4),
            "exit_match": e_ok,
            "stdout_match": out_ok,
            "stderr_match": err_ok,
            "files_match": f_ok,
            "expected_match": exp_ok,
        }
        if e_reason:
            rep["exit_reason"] = e_reason
        if not out_ok or not exp_ok:
            rep["stock_out_head"] = preview_bytes(sr.stdout)
            rep["leap_out_head"] = preview_bytes(lr.stdout)
            rep["stock_out_sha256"] = hashlib.sha256(sr.stdout).hexdigest()
            rep["leap_out_sha256"] = hashlib.sha256(lr.stdout).hexdigest()
            if not exp_ok and expected_out is not None:
                rep["expected_out_head"] = preview_bytes(expected_out)
                rep["expected_out_sha256"] = hashlib.sha256(expected_out).hexdigest()
        if not err_ok:
            rep["stock_err_head"] = preview_bytes(sr.stderr)
            rep["leap_err_head"] = preview_bytes(lr.stderr)
            rep["stock_err_sha256"] = hashlib.sha256(sr.stderr).hexdigest()
            rep["leap_err_sha256"] = hashlib.sha256(lr.stderr).hexdigest()
        if not f_ok:
            rep["stock_files"] = s_delta
            rep["leap_files"] = l_delta
        if mismatch_dir is not None and (not out_ok or not err_ok or not exp_ok):
            mismatch_dir.mkdir(parents=True, exist_ok=True)
            safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", prog_name or "prog")
            files_written: dict[str, str] = {}
            for key, content in (
                ("stock_stdout", sr.stdout),
                ("leap_stdout", lr.stdout),
                ("stock_stderr", sr.stderr),
                ("leap_stderr", lr.stderr),
            ):
                p = mismatch_dir / f"{safe}.r{idx}.{key}"
                p.write_bytes(content)
                files_written[key] = str(p)
            if not exp_ok and expected_out is not None:
                p = mismatch_dir / f"{safe}.r{idx}.expected"
                p.write_bytes(expected_out)
                files_written["expected"] = str(p)
            rep["mismatch_files"] = files_written
        round_reports.append(rep)

    return {
        "stock_run_rc": stock_rounds[-1][0].rc,
        "leap_run_rc": leap_rounds[-1][0].rc,
        "stock_timed_out": stock_timed_out,
        "leap_timed_out": leap_timed_out,
        "stock_run_s": round(statistics.median(sr.elapsed_s for sr, _ in stock_rounds), 4),
        "leap_run_s": round(statistics.median(lr.elapsed_s for lr, _ in leap_rounds), 4),
        "exit_match": exit_match,
        "stdout_match": stdout_match,
        "stderr_match": stderr_match,
        "files_match": files_match,
        "expected_match": expected_match,
        "has_expected_out": expected_out is not None,
        "deterministic": deterministic,
        "output_match": stdout_match and stderr_match and files_match and expected_match and deterministic,
        "measurement_lines_masked": masked_total,
        "round_results": round_reports,
    }


def eval_lake_exe(
    name: str,
    src_dir: Path,
    exe_name: str,
    args: list[str],
    run_env: dict[str, str],
    expected_exit: str,
    stock_lake: Path,
    leap_bin: Path,
    stock_home: Path,
    leap_home: Path,
    elan_home: Path,
    work_root: Path,
    toolchain: str,
    timeout: int = 300,
    rounds: int = 2,
    allow_measurement_lines: bool = False,
    check_file_effects: bool = True,
    expected_out_path: Path | None = None,
    expected_out_bytes: bytes | None = None,
    oracle_cmd: list[str] | None = None,
    mismatch_dir: Path | None = None,
) -> dict[str, Any]:
    res: dict[str, Any] = {"name": name, "exe": exe_name}
    stock_dir = work_root / f"{name}.stock"
    leap_dir = work_root / f"{name}.leap"
    shutil.copytree(src_dir, stock_dir, symlinks=True)
    shutil.copytree(src_dir, leap_dir, symlinks=True)
    for d in (stock_dir, leap_dir):
        (d / "lean-toolchain").write_text(toolchain + "\n")

    s_env = base_env(stock_home, elan_home)
    l_env = base_env(leap_home, elan_home)

    sb = run_cmd([str(stock_lake), "build", exe_name], stock_dir, s_env, timeout=timeout)
    res["stock_build_rc"] = sb.rc
    res["stock_build_timed_out"] = sb.timed_out
    res["stock_build_s"] = round(sb.elapsed_s, 3)
    if sb.timed_out or sb.rc != 0:
        res["stock_build_err"] = preview_bytes((sb.stderr or sb.stdout).strip()[-500:], 500)

    lb = run_cmd([str(leap_bin), "build", exe_name], leap_dir, l_env, timeout=timeout)
    res["leap_build_rc"] = lb.rc
    res["leap_build_timed_out"] = lb.timed_out
    res["leap_build_s"] = round(lb.elapsed_s, 3)
    leap_log = (lb.stdout + b"\n" + lb.stderr).decode("utf-8", errors="replace").strip()
    if lb.timed_out or lb.rc != 0:
        res["leap_build_err"] = leap_log[-500:]
    fallback = extract_fallback_reason(leap_log)
    if fallback:
        res["fallback_reason"] = fallback

    stock_exe = stock_dir / ".lake/build/bin" / exe_name
    leap_exe = leap_dir / ".lake/build/bin" / exe_name
    res["stock_exists"] = stock_exe.is_file()
    res["leap_exists"] = leap_exe.is_file()
    res["leap_native"] = leap_exe.is_file() and not is_launcher(leap_exe)
    if res["leap_exists"] and not res["leap_native"] and "fallback_reason" not in res:
        res["fallback_reason"] = "unknown (no fallback warning captured)"

    if sb.timed_out or lb.timed_out or sb.rc != 0 or lb.rc != 0 or not stock_exe.is_file() or not leap_exe.is_file():
        shutil.rmtree(stock_dir, ignore_errors=True)
        shutil.rmtree(leap_dir, ignore_errors=True)
        return res

    if expected_out_bytes is not None:
        expected_out: bytes | None = expected_out_bytes
    elif expected_out_path and expected_out_path.is_file():
        expected_out = expected_out_path.read_bytes()
    else:
        expected_out = None
    run_dir = work_root / "run"
    run_home = work_root / "run_home"
    stock_rounds: list[tuple[CmdResult, dict[str, Any]]] = []
    leap_rounds: list[tuple[CmdResult, dict[str, Any]]] = []
    stock_merged_rounds: list[bytes | None] = []
    leap_merged_rounds: list[bytes | None] = []
    oracle_ok = True
    oracle_errors: list[str] = []

    for r in range(rounds):
        order = ("stock", "leap") if r % 2 == 0 else ("leap", "stock")
        for arm in order:
            if run_home.exists():
                shutil.rmtree(run_home)
            run_home.mkdir(parents=True)
            stage_run_dir(src_dir, run_dir)
            (run_dir / "lean-toolchain").write_text(toolchain + "\n")
            shared_env = base_env(run_home, elan_home, run_env)
            exe = stock_exe if arm == "stock" else leap_exe
            resolved_args = [a.replace("{project}", str(run_dir)) for a in args]
            before = snapshot_tree(run_dir) if check_file_effects else {}
            rr = run_cmd([str(exe), *resolved_args], run_dir, shared_env, timeout=timeout)
            delta = diff_snapshots(before, snapshot_tree(run_dir)) if check_file_effects else {}
            merged_out: bytes | None = None
            if expected_out is not None and rr.stdout and rr.stderr and not rr.timed_out:
                if run_home.exists():
                    shutil.rmtree(run_home)
                run_home.mkdir(parents=True)
                stage_run_dir(src_dir, run_dir)
                (run_dir / "lean-toolchain").write_text(toolchain + "\n")
                mr = run_cmd([str(exe), *resolved_args], run_dir, shared_env, timeout=timeout, merge_stderr=True)
                if not mr.timed_out:
                    merged_out = mr.stdout
            if arm == "stock":
                stock_rounds.append((rr, delta))
                stock_merged_rounds.append(merged_out)
            else:
                leap_rounds.append((rr, delta))
                leap_merged_rounds.append(merged_out)
            if oracle_cmd:
                out_file = work_root / f"{name}.{arm}.r{r}.stdout"
                err_file = work_root / f"{name}.{arm}.r{r}.stderr"
                out_file.write_bytes(rr.stdout)
                err_file.write_bytes(rr.stderr)
                cmd = [
                    c.replace("{stdout}", str(out_file))
                    .replace("{stderr}", str(err_file))
                    .replace("{project}", str(run_dir))
                    .replace("{arm}", arm)
                    .replace("{rc}", "" if rr.rc is None else str(rr.rc))
                    for c in oracle_cmd
                ]
                oc = run_cmd(cmd, run_dir, base_env(run_home, elan_home), timeout=timeout)
                out_file.unlink(missing_ok=True)
                err_file.unlink(missing_ok=True)
                if oc.timed_out or oc.rc != 0:
                    oracle_ok = False
                    oracle_errors.append(
                        f"r{r}/{arm}: rc={oc.rc} timed_out={oc.timed_out} {preview_bytes(oc.stderr or oc.stdout)}"
                    )

    shutil.rmtree(run_dir, ignore_errors=True)
    shutil.rmtree(run_home, ignore_errors=True)

    res.update(
        evaluate_rounds(
            stock_rounds,
            leap_rounds,
            expected_exit=expected_exit,
            allow_measurement_lines=allow_measurement_lines,
            check_file_effects=check_file_effects,
            expected_out=expected_out,
            stock_merged_rounds=stock_merged_rounds,
            leap_merged_rounds=leap_merged_rounds,
            mismatch_dir=mismatch_dir,
            prog_name=name,
        )
    )
    res["oracle_match"] = oracle_ok
    if oracle_errors:
        res["oracle_errors"] = oracle_errors

    shutil.rmtree(stock_dir, ignore_errors=True)
    shutil.rmtree(leap_dir, ignore_errors=True)
    return res


def run_lean_bench_suite(
    args: argparse.Namespace,
    work_root: Path,
    filt: re.Pattern[str] | None,
    mismatch_dir: Path | None,
) -> list[dict[str, Any]]:
    bench_root = Path(args.lean_bench) / "benchmarks"
    results = []
    for d in sorted(bench_root.iterdir()):
        toml_path = d / "bench.toml"
        if not toml_path.is_file():
            continue
        cfg = tomllib.loads(toml_path.read_text())
        if cfg.get("kind") != "lake-exe":
            continue
        if filt and not filt.search(d.name):
            continue
        exp_rel = cfg.get("expect_output")
        exp_path = (d / exp_rel) if isinstance(exp_rel, str) else None
        print(f"[lean-bench] {d.name} ...", flush=True)
        r = eval_lake_exe(
            name=d.name,
            src_dir=d,
            exe_name=cfg["exe"],
            args=[str(a) for a in cfg.get("args", [])],
            run_env={k: str(v) for k, v in cfg.get("env", {}).items()},
            expected_exit="0",
            stock_lake=Path(args.stock_lake),
            leap_bin=Path(args.leap),
            stock_home=Path(args.stock_home),
            leap_home=Path(args.leap_home),
            elan_home=Path(args.elan_home),
            work_root=work_root,
            toolchain=args.toolchain,
            timeout=args.timeout,
            rounds=args.rounds,
            allow_measurement_lines=True,
            expected_out_path=exp_path,
            mismatch_dir=mismatch_dir,
        )
        r["suite"] = "lean-bench"
        print(
            f"  -> build(s={r['stock_build_rc']},l={r['leap_build_rc']}) "
            f"native={r['leap_native']} exit={r.get('exit_match')} "
            f"stdout={r.get('stdout_match')} stderr={r.get('stderr_match')} "
            f"exp={r.get('expected_match')} files={r.get('files_match')} "
            f"fallback={r.get('fallback_reason', '-')}",
            flush=True,
        )
        results.append(r)
    return results


def run_lean_compile_dir(
    suite_name: str,
    src_dir: Path,
    args: argparse.Namespace,
    work_root: Path,
    filt: re.Pattern[str] | None,
    mismatch_dir: Path | None,
) -> list[dict[str, Any]]:
    results = []
    allow_measurements = suite_name == "compile_bench"
    for lean_file in sorted(src_dir.glob("*.lean")):
        stem = lean_file.stem
        if filt and not filt.search(lean_file.name):
            continue
        if (src_dir / f"{lean_file.name}.no_compile").exists() or (src_dir / f"{lean_file.name}.no_compile_test").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "no_compile"})
            continue
        if (src_dir / f"{lean_file.name}.no_test").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "no_test"})
            continue
        if (src_dir / f"{lean_file.name}.before.sh").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "has_before_sh"})
            continue
        meta = parse_init_sh(src_dir / f"{lean_file.name}.init.sh")
        if meta.get("parse_err"):
            results.append({
                "suite": suite_name,
                "name": f"{suite_name}_{stem}",
                "source_file": lean_file.name,
                "parse_err": meta["parse_err"],
            })
            continue
        proj = work_root / f"stage_{suite_name}_{stem}"
        if proj.exists():
            shutil.rmtree(proj)
        proj.mkdir(parents=True)
        shutil.copy2(lean_file, proj / "Main.lean")
        if lean_file.name != "Main.lean":
            shutil.copy2(lean_file, proj / lean_file.name)
        for companion in src_dir.glob(f"{lean_file.name}.*"):
            if companion.name.endswith((".init.sh", ".out.expected", ".do_interpret", ".no_interpret", ".no_interpret_test")):
                continue
            if companion.is_file():
                shutil.copy2(companion, proj / companion.name)
        resolved_args = []
        for a in meta["args"]:
            cand = src_dir / a
            if cand.exists() and not (proj / a).exists():
                resolved_args.append(str(cand.resolve()))
            else:
                resolved_args.append(a)
        lakefile = 'name = "prog"\ndefaultTargets = ["prog"]\n\n[[lean_exe]]\nname = "prog"\nroot = "Main"\n'
        (proj / "lakefile.toml").write_text(lakefile)
        exp_path = src_dir / f"{lean_file.name}.out.expected"
        out_ignored = (src_dir / f"{lean_file.name}.out.ignored").exists()
        exp_bytes: bytes | None
        if out_ignored:
            exp_bytes = None
        elif exp_path.is_file():
            exp_bytes = exp_path.read_bytes()
        else:
            exp_bytes = b""
        print(f"[{suite_name}] {lean_file.name} ...", flush=True)
        r = eval_lake_exe(
            name=f"{suite_name}_{stem}",
            src_dir=proj,
            exe_name="prog",
            args=resolved_args,
            run_env=meta["env"],
            expected_exit=meta["exit"],
            stock_lake=Path(args.stock_lake),
            leap_bin=Path(args.leap),
            stock_home=Path(args.stock_home),
            leap_home=Path(args.leap_home),
            elan_home=Path(args.elan_home),
            work_root=work_root,
            toolchain=args.toolchain,
            timeout=args.timeout,
            rounds=args.rounds,
            allow_measurement_lines=allow_measurements,
            expected_out_bytes=exp_bytes,
            mismatch_dir=mismatch_dir,
        )
        r["suite"] = suite_name
        r["source_file"] = lean_file.name
        shutil.rmtree(proj, ignore_errors=True)
        print(
            f"  -> build(s={r['stock_build_rc']},l={r['leap_build_rc']}) "
            f"native={r['leap_native']} exit={r.get('exit_match')} "
            f"stdout={r.get('stdout_match')} stderr={r.get('stderr_match')} "
            f"exp={r.get('expected_match')} files={r.get('files_match')} "
            f"fallback={r.get('fallback_reason', '-')}",
            flush=True,
        )
        results.append(r)
    return results


def load_project_manifest(manifest_path: Path, project_root: Path | None = None) -> list[dict[str, Any]]:
    cfg = tomllib.loads(manifest_path.read_text())
    entries = cfg.get("program", [])
    if not isinstance(entries, list) or not entries:
        raise ValueError(f"{manifest_path}: expected non-empty [[program]] array")
    base = project_root if project_root is not None else manifest_path.parent
    out = []
    for item in entries:
        for req in ("name", "project", "exe"):
            if req not in item:
                raise ValueError(f"{manifest_path}: [[program]] entry missing {req!r}")
        proj_path = Path(item["project"])
        if not proj_path.is_absolute():
            proj_path = (base / proj_path).resolve()
        exp_path = None
        if "expected_out" in item:
            ep = Path(item["expected_out"])
            exp_path = ep if ep.is_absolute() else (base / ep).resolve()
        out.append({
            "name": str(item["name"]),
            "project": proj_path,
            "exe": str(item["exe"]),
            "args": [str(a) for a in item.get("args", [])],
            "env": {str(k): str(v) for k, v in item.get("env", {}).items()},
            "expected_exit": str(item.get("expected_exit", "0")),
            "allow_measurement_lines": bool(item.get("allow_measurement_lines", False)),
            "check_file_effects": bool(item.get("check_file_effects", True)),
            "expected_out": exp_path,
            "oracle": [str(c) for c in item["oracle"]] if "oracle" in item else None,
        })
    return out


def run_project_suite(
    args: argparse.Namespace,
    work_root: Path,
    filt: re.Pattern[str] | None,
    mismatch_dir: Path | None,
) -> list[dict[str, Any]]:
    manifest = Path(args.project_manifest)
    project_root = Path(args.project_root) if args.project_root else None
    entries = load_project_manifest(manifest, project_root=project_root)
    results = []
    for entry in entries:
        if filt and not filt.search(entry["name"]):
            continue
        print(f"[project] {entry['name']} ({entry['exe']}) ...", flush=True)
        r = eval_lake_exe(
            name=entry["name"],
            src_dir=entry["project"],
            exe_name=entry["exe"],
            args=entry["args"],
            run_env=entry["env"],
            expected_exit=entry["expected_exit"],
            stock_lake=Path(args.stock_lake),
            leap_bin=Path(args.leap),
            stock_home=Path(args.stock_home),
            leap_home=Path(args.leap_home),
            elan_home=Path(args.elan_home),
            work_root=work_root,
            toolchain=args.toolchain,
            timeout=args.timeout,
            rounds=args.rounds,
            allow_measurement_lines=entry["allow_measurement_lines"],
            check_file_effects=entry["check_file_effects"],
            expected_out_path=entry["expected_out"],
            oracle_cmd=entry["oracle"],
            mismatch_dir=mismatch_dir,
        )
        r["suite"] = "project"
        print(
            f"  -> build(s={r['stock_build_rc']},l={r['leap_build_rc']}) "
            f"native={r['leap_native']} exit={r.get('exit_match')} "
            f"stdout={r.get('stdout_match')} stderr={r.get('stderr_match')} "
            f"exp={r.get('expected_match')} files={r.get('files_match')} "
            f"oracle={r.get('oracle_match')} fallback={r.get('fallback_reason', '-')}",
            flush=True,
        )
        results.append(r)
    return results


def summarize_rows(rows: list[dict[str, Any]], require_native: bool) -> dict[str, Any]:
    runnable = [r for r in rows if not r.get("skipped")]
    skipped_by_reason: dict[str, list[str]] = {}
    for r in rows:
        reason = r.get("skipped")
        if reason:
            skipped_by_reason.setdefault(str(reason), []).append(str(r.get("name")))
    launchers_by_reason: dict[str, list[str]] = {}
    for r in runnable:
        if r.get("leap_exists") and not r.get("leap_native"):
            reason = str(r.get("fallback_reason") or "unknown")
            launchers_by_reason.setdefault(reason, []).append(str(r.get("name")))
    native = sum(1 for r in runnable if r.get("leap_native"))
    matched = sum(1 for r in runnable if row_passed(r, require_native=False))
    with_expected = sum(1 for r in runnable if r.get("has_expected_out"))
    failed = [r for r in runnable if not row_passed(r, require_native=require_native)]
    return {
        "total": len(rows),
        "runnable": len(runnable),
        "native": native,
        "matched": matched,
        "with_expected_out": with_expected,
        "skipped": len(rows) - len(runnable),
        "skipped_by_reason": skipped_by_reason,
        "launchers": sum(len(v) for v in launchers_by_reason.values()),
        "launchers_by_reason": launchers_by_reason,
        "failed": [str(r.get("name")) for r in failed],
    }


def default_toolchain() -> str:
    tc = Path(__file__).resolve().parents[2] / "leap/lean-meta/lean-toolchain"
    return tc.read_text().strip() if tc.is_file() else "leanprover/lean4:v4.37.0"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--suite", choices=["lean-bench", "compile-bench", "compile", "project", "all"], default="all")
    ap.add_argument("--leap", required=True, help="Path to leap binary")
    ap.add_argument("--stock-lake", required=True, help="Path to stock lake binary")
    ap.add_argument("--leap-home", required=True, help="HOME for leap (with compiler kit installed or reachable)")
    ap.add_argument("--stock-home", required=True, help="HOME for stock lake")
    ap.add_argument("--elan-home", default=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    ap.add_argument("--toolchain", default=default_toolchain())
    ap.add_argument("--lean-bench", help="Path to lean-bench checkout (required for lean-bench/all)")
    ap.add_argument("--lean4-src", help="Path to lean4 source checkout (required for compile/compile-bench/all)")
    ap.add_argument("--project-manifest", help="Path to TOML manifest of [[program]] targets (for project/all)")
    ap.add_argument("--project-root", help="Optional base directory for relative project paths in --project-manifest")
    ap.add_argument("--filter", default="", help="Regular expression matching program names")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--allow-launcher", action="store_true", help="Do not fail when a program falls back to the launcher")
    ap.add_argument("--out", help="Optional JSON output path")
    args = ap.parse_args()

    if args.rounds < 1:
        ap.error("--rounds must be >= 1")
    suites = ["lean-bench", "compile-bench", "compile"] if args.suite == "all" else [args.suite]
    if args.suite == "all" and args.project_manifest:
        suites.append("project")
    if "lean-bench" in suites and not args.lean_bench:
        ap.error("--lean-bench is required for suite lean-bench/all")
    if ("compile" in suites or "compile-bench" in suites) and not args.lean4_src:
        ap.error("--lean4-src is required for suite compile/compile-bench/all")
    if "project" in suites and not args.project_manifest:
        ap.error("--project-manifest is required for suite project")

    out_path = Path(args.out) if args.out else None
    mismatch_dir = out_path.with_suffix(".mismatches") if out_path else None
    filt = re.compile(args.filter) if args.filter else None
    work_root = Path(tempfile.mkdtemp(prefix="leap-compiled-programs-"))
    rows: list[dict[str, Any]] = []
    try:
        for suite in suites:
            if suite == "lean-bench":
                rows.extend(run_lean_bench_suite(args, work_root, filt, mismatch_dir))
            elif suite == "compile-bench":
                rows.extend(run_lean_compile_dir("compile_bench", Path(args.lean4_src) / "tests/compile_bench", args, work_root, filt, mismatch_dir))
            elif suite == "compile":
                rows.extend(run_lean_compile_dir("compile", Path(args.lean4_src) / "tests/compile", args, work_root, filt, mismatch_dir))
            else:
                rows.extend(run_project_suite(args, work_root, filt, mismatch_dir))
    finally:
        shutil.rmtree(work_root, ignore_errors=True)

    require_native = not args.allow_launcher
    summary = summarize_rows(rows, require_native=require_native)
    if out_path:
        out_path.write_text(json.dumps({"summary": summary, "rows": rows}, indent=2) + "\n")

    print(
        f"compiled-programs: {summary['native']}/{summary['runnable']} native, "
        f"{summary['matched']}/{summary['runnable']} matched, "
        f"{summary['with_expected_out']} with expected_out, "
        f"{summary['skipped']} skipped, {summary['launchers']} launchers, "
        f"{len(summary['failed'])} failed"
    )
    for reason, names in sorted(summary["skipped_by_reason"].items()):
        print(f"  SKIP ({reason}, {len(names)}): {', '.join(names)}")
    for reason, names in sorted(summary["launchers_by_reason"].items()):
        print(f"  LAUNCHER ({reason}, {len(names)}): {', '.join(names)}")
    for r in rows:
        if not r.get("skipped") and not row_passed(r, require_native=require_native):
            print(
                f"  FAIL {r['name']}: build=({r.get('stock_build_rc')},{r.get('leap_build_rc')}) "
                f"native={r.get('leap_native')} exit={r.get('exit_match')} "
                f"stdout={r.get('stdout_match')} stderr={r.get('stderr_match')} "
                f"exp={r.get('expected_match')} files={r.get('files_match')} "
                f"det={r.get('deterministic')} oracle={r.get('oracle_match')} "
                f"parse_err={r.get('parse_err', '-')} reason={r.get('fallback_reason', '-')}"
            )
    return 1 if summary["failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
