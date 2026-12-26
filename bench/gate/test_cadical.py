#!/usr/bin/env python3
"""Unit tests for bench/cadical.sh and its alignment with stock Lean's CaDiCaL version."""
from __future__ import annotations

import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[2]
CADICAL_SH = REPO / "bench" / "cadical.sh"
LEAN_TOOLCHAIN = REPO / "leap" / "lean-meta" / "lean-toolchain"
LEAN_PATCHES = REPO / "leap" / "lean-meta" / "lean-patches.tsv"


def parse_cadical_pin(text: str) -> tuple[str, str]:
    match = re.search(r"^tag=(rel-\S+)\s+commit=([0-9a-f]{40})\s*$", text, re.MULTILINE)
    if not match:
        raise AssertionError("bench/cadical.sh must pin tag=rel-... and 40-hex commit=...")
    return match.group(1), match.group(2)


def stock_cadical_path(elan_home: Path, version: str) -> Path:
    return elan_home / "toolchains" / f"leanprover--lean4---v{version}" / "bin" / "cadical"


def write_stub_cadical(path: Path, version: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!/usr/bin/env sh\necho '{version}'\n", encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


class CadicalTests(unittest.TestCase):
    def test_cadical_sh_matches_stock_lean_version(self) -> None:
        tag, _ = parse_cadical_pin(CADICAL_SH.read_text(encoding="utf-8"))
        toolchain = LEAN_TOOLCHAIN.read_text(encoding="utf-8").strip()
        prefix = "leanprover/lean4:v"
        self.assertTrue(toolchain.startswith(prefix), f"unexpected lean-toolchain: {toolchain!r}")
        base_version = toolchain[len(prefix):]

        elan_home = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))
        stock_bin = stock_cadical_path(elan_home, base_version)
        self.assertTrue(stock_bin.is_file(), f"stock Lean cadical not found at {stock_bin}")
        stock_version = subprocess.check_output([str(stock_bin), "--version"], text=True).strip()
        self.assertEqual(
            tag,
            f"rel-{stock_version}",
            f"bench/cadical.sh pins {tag}, but stock Lean {toolchain} ships CaDiCaL {stock_version}",
        )

        self.assertTrue(LEAN_PATCHES.is_file(), f"missing {LEAN_PATCHES}")
        for line in LEAN_PATCHES.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            patch_version = stripped.split()[0]
            patch_bin = stock_cadical_path(elan_home, patch_version)
            if patch_bin.is_file():
                got = subprocess.check_output([str(patch_bin), "--version"], text=True).strip()
                self.assertEqual(
                    got,
                    stock_version,
                    f"stock Lean v{patch_version} ships CaDiCaL {got}, expected {stock_version}",
                )

    def test_cadical_sh_rejects_patch_version_mismatch(self) -> None:
        tag, _ = parse_cadical_pin(CADICAL_SH.read_text(encoding="utf-8"))
        version = tag.removeprefix("rel-")
        patches = [
            line.strip().split()[0]
            for line in LEAN_PATCHES.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        ]
        if len(patches) < 2:
            self.skipTest("lean-patches.tsv lists only the base version")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elan_home = root / "elan"
            write_stub_cadical(stock_cadical_path(elan_home, patches[0]), version)
            write_stub_cadical(stock_cadical_path(elan_home, patches[1]), "9.9.9")
            env = {**os.environ, "ELAN_HOME": str(elan_home)}
            proc = subprocess.run(
                ["bash", str(CADICAL_SH), str(root / "set"), "/nonexistent"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(f"stock Lean v{patches[1]} cadical 9.9.9 differs", proc.stderr)

    def test_cadical_sh_rejects_stock_version_mismatch(self) -> None:
        toolchain = LEAN_TOOLCHAIN.read_text(encoding="utf-8").strip()
        base_version = toolchain.removeprefix("leanprover/lean4:v")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elan_home = root / "elan"
            write_stub_cadical(stock_cadical_path(elan_home, base_version), "9.9.9")
            env = {**os.environ, "ELAN_HOME": str(elan_home)}
            proc = subprocess.run(
                ["bash", str(CADICAL_SH), str(root / "set"), "/nonexistent"],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("does not match stock Lean", proc.stderr)

    def test_cadical_sh_reuses_matching_previous(self) -> None:
        tag, commit = parse_cadical_pin(CADICAL_SH.read_text(encoding="utf-8"))
        version = tag.removeprefix("rel-")
        toolchain = LEAN_TOOLCHAIN.read_text(encoding="utf-8").strip()
        base_version = toolchain.removeprefix("leanprover/lean4:v")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elan_home = root / "elan"
            write_stub_cadical(stock_cadical_path(elan_home, base_version), version)
            prev = root / "prev"
            write_stub_cadical(prev / "bin" / "cadical", version)
            (prev / "bin" / "cadical.commit").write_text(f"{commit}\n", encoding="utf-8")
            out_set = root / "set"
            env = {**os.environ, "ELAN_HOME": str(elan_home)}
            proc = subprocess.run(
                ["bash", str(CADICAL_SH), str(out_set), str(prev)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual((out_set / "bin" / "cadical.commit").read_text(encoding="utf-8").strip(), commit)
            got = subprocess.check_output([str(out_set / "bin" / "cadical"), "--version"], text=True).strip()
            self.assertEqual(got, version)


if __name__ == "__main__":
    unittest.main()
