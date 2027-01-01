#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-consts.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("lean_consts", HERE / "lean-consts.py")
assert spec is not None and spec.loader is not None
lc = importlib.util.module_from_spec(spec)
import sys
sys.modules["lean_consts"] = lc
spec.loader.exec_module(lc)


class TestLeanConsts(unittest.TestCase):
    def test_strip_comments_and_cfg_tests_preserves_lines(self) -> None:
        src = (
            'fn live() {\n'
            '    // self.mk_const_app("Commented.Fake", &[], &[]);\n'
            '    /* self.m.n("BlockComment.Fake"); /* nested */ */\n'
            '    let _ = self.mk_const_app("Nat.zero", &[], &[]);\n'
            '}\n'
            '#[cfg(test)]\n'
            'mod tests {\n'
            '    fn t() {\n'
            '        let _ = (\'{\', r#"}"#);\n'
            '        self.mk_const_app("TestOnly.Fake", &[], &[]);\n'
            '    }\n'
            '}\n'
            'fn after() {\n'
            '    let _ = self.m.n("Lean.HasNotBit");\n'
            '}\n'
        )
        sites = lc.extract_sites("leap/src/elab/example.rs", src)
        self.assertEqual([(s.raw, s.line) for s in sites], [("Nat.zero", 4), ("Lean.HasNotBit", 14)])

    def test_extracts_direct_omega_dotted_and_sym(self) -> None:
        src = (
            'fn f() {\n'
            '    self.mk_const_app("Nat.hasNotBit", &[], &[]);\n'
            '    self.oapp("Coeffs.get", &[]);\n'
            '    self.m.n("Lean.Grind.nestedProof");\n'
            '    self.m.n("x");\n'
            '    self.mk_const_app("Leap.helper", &[], &[]);\n'
            '}\n'
        )
        sites = lc.extract_sites("leap/src/elab/example.rs", src)
        by_raw = {s.raw: s for s in sites}
        self.assertEqual(set(by_raw), {"Nat.hasNotBit", "Coeffs.get", "Lean.Grind.nestedProof"})
        self.assertEqual(
            by_raw["Coeffs.get"].candidates,
            ("Lean.Omega.Coeffs.get", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"),
        )

        sym_src = 'names! {\n    arrow = "Lean.Arrow",\n    nat = "Nat",\n}\n'
        sym_sites = lc.extract_sites(lc.SYM_NAMES_FILE, sym_src)
        self.assertEqual([s.raw for s in sym_sites], ["Lean.Arrow", "Nat"])

    def test_check_sites_flags_missing_and_stale_allowlist(self) -> None:
        sites = [
            lc.Site("leap/src/a.rs", 10, "Nat.hasNotBit", ("Nat.hasNotBit",)),
            lc.Site(
                "leap/src/b.rs",
                20,
                "Coeffs.get",
                ("Lean.Omega.Coeffs.get", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"),
            ),
            lc.Site("leap/src/c.rs", 30, "Allowed.NonConst", ("Allowed.NonConst",)),
        ]
        # `Lean.Omega.Coeffs.get` is present (not in missing), while `Nat.hasNotBit` is missing.
        missing = {"Nat.hasNotBit", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"}
        allow = {"Allowed.NonConst": "ok", "Unused.Entry": "stale"}
        unresolved, stale = lc.check_sites(sites, missing, allow)
        self.assertEqual([s.raw for s in unresolved], ["Nat.hasNotBit"])
        self.assertEqual(stale, ["Unused.Entry"])

    def test_live_toolchain_check_passes_on_worktree(self) -> None:
        root = lc.repo_root(HERE)
        toolchain, _ = lc.read_sources_worktree(root)
        if lc.elan_toolchain_dir(toolchain) is None:
            self.skipTest(f"stock toolchain {toolchain} not installed")
        self.assertEqual(lc.main(["--worktree", "--require-installed"]), 0)


if __name__ == "__main__":
    unittest.main()
