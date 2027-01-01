#!/usr/bin/env python3
"""Unit tests for bench/gate/thread-scope-check.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "thread-scope-check.py"
TABLE = "bench/gate/thread-scopes.tsv"
HEADER = "# allow-list\n"


class ThreadScopeCheckTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.write(
            "leap/src/ok.rs",
            "fn safe() {\n"
            "    leap_sys::process::scope(|s| { s.spawn(|| {}); });\n"
            "}\n"
            "fn post_fork() {\n"
            "    std::thread::scope(|s| { s.spawn(|| {}); });\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    #[test]\n"
            "    fn allowed_in_tests() {\n"
            "        std::thread::scope(|s| { s.spawn(|| {}); });\n"
            "    }\n"
            "}\n",
        )
        self.write(TABLE, HEADER + "leap/src/ok.rs\tpost_fork\t1\tnever precedes fork()\n")
        self.base = self.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def check(self, head):
        r = subprocess.run(
            [sys.executable, str(SCRIPT), "check", self.base, head],
            cwd=self.repo, capture_output=True, text=True,
        )
        return r.returncode, r.stderr

    def test_clean_baseline_and_test_only_sites_pass(self):
        self.assertEqual(self.check(self.base), (0, ""))
        # Comments, string literals, standalone #[test] fns, and files under tests/ are ignored.
        self.write(
            "leap/src/ignored.rs",
            "// std::thread::scope(|_| {})\n"
            "const DOC: &str = \"std::thread::scope\";\n"
            "#[test]\n"
            "fn standalone_test() { std::thread::scope(|_| {}); }\n"
            "#[cfg(test)]\n"
            "#[allow(dead_code)]\n"
            "mod multi_attr_tests { fn h() { std::thread::scope(|_| {}); } }\n",
        )
        self.write("leap/tests/it.rs", "fn t() { std::thread::scope(|_| {}); }\n")
        self.assertEqual(self.check(self.commit("ignored sites")), (0, ""))

    def test_unlisted_site_and_import_bypass_fail(self):
        self.write("leap/src/bad.rs", "fn prefork() { std::thread::scope(|_| {}); }\n")
        code, err = self.check(self.commit("unlisted"))
        self.assertEqual(code, 1)
        self.assertIn("leap/src/bad.rs prefork (unlisted raw std::thread::scope)", err)

        # Importing `use std::thread::scope` cannot bypass the check.
        self.write("leap/src/bad.rs", "use std::thread::scope;\nfn prefork() { scope(|_| {}); }\n")
        code, err = self.check(self.commit("import bypass"))
        self.assertEqual(code, 1)
        self.assertIn("leap/src/bad.rs (top level) (unlisted raw std::thread::scope)", err)

        # Kernel crate is also covered.
        self.write("leap/src/bad.rs", "fn ok() {}\n")
        self.write("kernel/src/k.rs", "fn kfn() { std::thread::scope(|_| {}); }\n")
        code, err = self.check(self.commit("kernel site"))
        self.assertEqual(code, 1)
        self.assertIn("kernel/src/k.rs kfn (unlisted raw std::thread::scope)", err)

    def test_allow_listed_with_reason_passes_and_todo_fails(self):
        self.write("leap/src/new.rs", "fn helper() { std::thread::scope(|_| {}); }\n")
        self.write(
            TABLE,
            HEADER
            + "leap/src/new.rs\thelper\t1\tTODO: explain\n"
            + "leap/src/ok.rs\tpost_fork\t1\tnever precedes fork()\n",
        )
        code, err = self.check(self.commit("todo reason"))
        self.assertEqual(code, 1)
        self.assertIn("needs a non-TODO reason", err)

        self.write(
            TABLE,
            HEADER
            + "leap/src/new.rs\thelper\t1\truns after module builds finish; never forks\n"
            + "leap/src/ok.rs\tpost_fork\t1\tnever precedes fork()\n",
        )
        self.assertEqual(self.check(self.commit("real reason")), (0, ""))

    def test_stale_entry_fails_and_seed_updates_preserving_reasons(self):
        self.write("leap/src/ok.rs", "fn post_fork() { leap_sys::process::scope(|_| {}); }\n")
        code, err = self.check(self.commit("migrated"))
        self.assertEqual(code, 1)
        self.assertIn("stale entry", err)

        # Keep one existing entry and add a new tracked site, run seed, confirm old stale removed,
        # existing reason preserved, and new seeded with TODO.
        self.write("leap/src/keep.rs", "fn kept() { std::thread::scope(|_| {}); }\n")
        self.write(
            TABLE,
            HEADER
            + "leap/src/keep.rs\tkept\t1\texisting verified reason\n"
            + "leap/src/ok.rs\tpost_fork\t1\tnever precedes fork()\n",
        )
        self.write("leap/src/extra.rs", "fn work() { std::thread::scope(|_| {}); }\n")
        self.git("add", "leap/src/keep.rs", "leap/src/extra.rs")
        subprocess.run([sys.executable, str(SCRIPT), "seed"], cwd=self.repo, check=True)
        seeded = (self.repo / TABLE).read_text()
        self.assertNotIn("post_fork", seeded)
        self.assertIn("leap/src/keep.rs\tkept\t1\texisting verified reason", seeded)
        self.assertIn("leap/src/extra.rs\twork\t1\tTODO:", seeded)


if __name__ == "__main__":
    unittest.main()
