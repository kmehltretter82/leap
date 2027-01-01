#!/usr/bin/env python3
"""bench/gate/thread-scope-check.py check [BASE] HEAD | seed: allow-list gate for raw `std::thread::scope`.

On macOS, `std::thread::scope` implicitly parks the calling thread (`Thread::park()`), which lazily allocates a
non-inherited `dispatch_semaphore_t` Mach port in TLS; if the process later calls `fork()`, the child inherits a
stale port handle and traps with `SIGTRAP` the next time it parks. Pre-fork code must use `leap_sys::process::scope`
instead, which joins every spawned handle before the underlying scope ends.

bench/gate/thread-scopes.tsv allow-lists every non-test raw `std::thread::scope` (or `thread::scope` /
`use std::thread::scope`) site under `leap/` and `kernel/`, as tab-separated:

  FILE    FUNCTION    COUNT    REASON

after `#` header comments. Line numbers are not recorded so moving code causes no churn. Every entry must carry a
non-empty REASON explaining why the site never executes on a thread that later calls `fork()`.

check: exits 1 when HEAD's non-test raw `std::thread::scope` sites differ from HEAD's `bench/gate/thread-scopes.tsv`
(unlisted or increased sites, stale/removed entries, malformed rows, or placeholder `TODO` reasons). Accepts either
`check HEAD` or `check BASE HEAD` (matching the other landing guards).
seed: updates `bench/gate/thread-scopes.tsv` from the working tree while preserving existing REASON values and `#`
comments (new sites get a `TODO:` placeholder that `check` rejects until explained).
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

TABLE = 'bench/gate/thread-scopes.tsv'
ROOTS = ('leap', 'kernel')

# Comments, raw/plain string literals, and character literals (same lexical stripping as heartbeat-check.py).
LITERALS = re.compile('|'.join([
    r'//[^\n]*',
    r'/\*.*?\*/',
    r'(?<!\w)b?r(#*)".*?"\1',
    r'"(?:\\.|[^"\\])*"',
    r"'(?:\\.|[^'\\])'",
]), re.S)

# Raw `std::thread::scope`, `thread::scope`, or `use std::thread::{..., scope, ...}` / `use std::thread::scope`.
# Does NOT match `leap_sys::process::scope` or method calls like `.scope()`.
SCOPE = re.compile(
    r'(?:::)?\b(?:std\s*::\s*)?thread\s*::\s*scope\b'
    r'|\buse\s+(?:::)?std\s*::\s*thread\s*::\s*(?:\{[^}]*\bscope\b|scope\b)'
)

# Match attributes, fn definitions, mod definitions, and delimiters to track enclosing functions and test items.
# Handles multi-attribute items like `#[cfg(test)] #[allow(...)] mod tests { ... }` and standalone `#[test] fn ...`.
TEST_ATTR = re.compile(
    r'#\s*\[\s*(?:test|cfg\s*\(\s*(?:test|all\s*\([^)]*\btest\b[^)]*\))\s*\))\s*\]'
)
TOKENS = re.compile(
    r'#\s*\[\s*(?:test|cfg\s*\(\s*(?:test|all\s*\([^)]*\btest\b[^)]*\))\s*\))\s*\]'
    r'|\bfn\s+(\w+)'
    r'|\bmod\s+\w+\b'
    r'|[{}();\[\]]'
)


def code(text: str) -> str:
    """TEXT without comments and literal contents, preserving byte/char offsets."""
    def blank(m: re.Match[str]) -> str:
        s = m.group(0)
        return re.sub(r'[^\n]', ' ', s) if s.startswith('/') else s[0] + ' ' * (len(s) - 2) + s[-1]
    return LITERALS.sub(blank, text)


def parse_spans(c: str) -> tuple[list[tuple[int, int]], list[tuple[int, int, str]]]:
    """Return (test_spans, fn_spans) where test_spans are (start, end) of #[cfg(test)] mod / #[test] fn items
    and fn_spans are (start, end, name) of non-test function bodies."""
    test_spans: list[tuple[int, int]] = []
    fn_spans: list[tuple[int, int, str]] = []
    # stack entries: (start_brace_idx, fn_name_or_None, is_test_block)
    stack: list[tuple[int, str | None, bool]] = []
    pending_fn: str | None = None
    pending_test = False
    nest = 0  # depth inside () or []

    for m in TOKENS.finditer(c):
        t = m.group(0)
        if t in '([':
            nest += 1
        elif t in ')]':
            nest = max(0, nest - 1)
        elif nest == 0 and TEST_ATTR.fullmatch(t):
            pending_test = True
        elif nest == 0 and m.group(1):
            pending_fn = m.group(1)
        elif nest == 0 and t.startswith('mod'):
            # `mod foo { ... }` or `mod foo;` — clear any stray pending_fn.
            pending_fn = None
        elif t == '{':
            stack.append((m.start(), pending_fn, pending_test))
            pending_fn = None
            pending_test = False
        elif t == ';' and nest == 0:
            # Statement or item without a `{}` body (e.g. `mod foo;` or `fn foo();`).
            pending_fn = None
            pending_test = False
        elif t == '}' and stack:
            start, name, is_test = stack.pop()
            if is_test:
                test_spans.append((start, m.end()))
            elif name:
                fn_spans.append((start, m.end(), name))
    return test_spans, fn_spans


def sites(text: str) -> list[str]:
    """List enclosing function names (or '(top level)') for every non-test raw `std::thread::scope` site."""
    c = code(text)
    if not SCOPE.search(c):
        return []
    test_spans, fn_spans = parse_spans(c)
    out: list[str] = []
    for m in SCOPE.finditer(c):
        pos = m.start()
        if any(a <= pos < b for a, b in test_spans):
            continue
        inside = [(b - a, name) for a, b, name in fn_spans if a <= pos < b]
        out.append(min(inside)[1] if inside else '(top level)')
    return out


def tally(sources: list[tuple[str, str]]) -> Counter[tuple[str, str]]:
    """Count non-test raw `std::thread::scope` sites as Counter[(file, function)]."""
    counts: Counter[tuple[str, str]] = Counter()
    for path, text in sources:
        if 'scope' not in text:
            continue
        for fn in sites(text):
            counts[(path, fn)] += 1
    return counts


def rust_files(rev: str | None = None) -> list[str]:
    if rev:
        names = subprocess.run(
            ['git', 'ls-tree', '-r', '-z', '--name-only', rev, '--', *ROOTS],
            capture_output=True, text=True, check=True,
        ).stdout.split('\0')
    else:
        names = subprocess.run(
            ['git', 'ls-files', '-z', '--', *ROOTS],
            capture_output=True, text=True, check=True,
        ).stdout.split('\0')
    return sorted(
        f for f in names
        if f.endswith('.rs') and '/tests/' not in f and '/benches/' not in f
    )


def working_tree() -> Counter[tuple[str, str]]:
    return tally([(f, Path(f).read_text(errors='replace')) for f in rust_files() if Path(f).is_file()])


def at(rev: str) -> Counter[tuple[str, str]]:
    files = rust_files(rev)
    if not files:
        return Counter()
    batch = subprocess.run(
        ['git', 'cat-file', '--batch'],
        input=''.join(f'{rev}:{f}\n' for f in files).encode(),
        capture_output=True, check=True,
    ).stdout
    sources: list[tuple[str, str]] = []
    pos = 0
    for f in files:
        header_end = batch.index(b'\n', pos)
        size = int(batch[pos:header_end].split()[2])
        sources.append((f, batch[header_end + 1:header_end + 1 + size].decode(errors='replace')))
        pos = header_end + 1 + size + 1
    return tally(sources)


def parse_table(text: str) -> tuple[dict[tuple[str, str], tuple[int, str]], list[str], list[str]]:
    """Parse TABLE into (entries[(file, fn)] = (count, reason), comment_lines, format_errors)."""
    entries: dict[tuple[str, str], tuple[int, str]] = {}
    comments: list[str] = []
    errors: list[str] = []
    for lineno, raw in enumerate(text.splitlines(), 1):
        if raw.startswith('#') or not raw.strip():
            comments.append(raw)
            continue
        parts = raw.split('\t')
        if len(parts) != 4:
            errors.append(f'  {TABLE}:{lineno}: expected 4 tab-separated columns (FILE, FUNCTION, COUNT, REASON)')
            continue
        f, fn, count_s, reason = parts
        try:
            count = int(count_s)
        except ValueError:
            errors.append(f'  {TABLE}:{lineno}: invalid count {count_s!r}')
            continue
        if count < 1:
            errors.append(f'  {TABLE}:{lineno}: count must be >= 1, got {count}')
            continue
        reason_clean = reason.strip()
        if not reason_clean or reason_clean.upper().startswith('TODO'):
            errors.append(f'  {TABLE}:{lineno}: {f} {fn} needs a non-TODO reason confirming it never precedes fork()')
            continue
        key = (f, fn)
        if key in entries:
            errors.append(f'  {TABLE}:{lineno}: duplicate entry for {f} {fn}')
            continue
        entries[key] = (count, reason_clean)
    return entries, comments, errors


def render(counts: Counter[tuple[str, str]], old_entries: dict[tuple[str, str], tuple[int, str]], comments: list[str]) -> str:
    rows = []
    for key in sorted(counts):
        reason = old_entries[key][1] if key in old_entries else 'TODO: explain why this site never precedes fork()'
        rows.append(f'{key[0]}\t{key[1]}\t{counts[key]}\t{reason}')
    return '\n'.join(comments + rows) + '\n'


def describe(key: tuple[str, str], n: int) -> str:
    f, fn = key
    return f'{f} {fn}' + (f' ×{n}' if n != 1 else '')


def main() -> int:
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    mode = sys.argv[1]
    if mode == 'seed':
        old_text = Path(TABLE).read_text() if Path(TABLE).is_file() else (
            '# bench/gate/thread-scopes.tsv: non-test raw std::thread::scope sites allow-listed as never preceding fork().\n'
            '# Columns (tab-separated): FILE, FUNCTION, COUNT, REASON.\n'
        )
        old_entries, comments, _ = parse_table(old_text)
        Path(TABLE).write_text(render(working_tree(), old_entries, comments))
        return 0
    if mode != 'check' or len(sys.argv) not in (3, 4):
        sys.exit(f'thread-scope-check.py: usage: check [BASE] HEAD | seed')
    head = sys.argv[-1]
    shown = subprocess.run(['git', 'show', f'{head}:{TABLE}'], capture_output=True, text=True)
    if shown.returncode != 0:
        print(f'missing {TABLE} at {head}', file=sys.stderr)
        return 1
    entries, _, errors = parse_table(shown.stdout)
    now = at(head)
    problems: list[str] = list(errors)
    for key in sorted(set(now) | set(entries)):
        actual = now.get(key, 0)
        allowed = entries[key][0] if key in entries else 0
        if actual > allowed:
            if allowed == 0:
                problems.append(f'  {describe(key, actual)} (unlisted raw std::thread::scope)')
            else:
                problems.append(f'  {describe(key, actual)} (only {allowed} allow-listed in {TABLE})')
        elif actual < allowed:
            if actual == 0:
                problems.append(f'  {describe(key, allowed)} (stale entry in {TABLE}; remove it)')
            else:
                problems.append(f'  {describe(key, actual)} (stale count {allowed} in {TABLE}; lower to {actual})')
    if problems:
        print(f'raw std::thread::scope sites differ from {TABLE}:', file=sys.stderr)
        print('\n'.join(problems), file=sys.stderr)
        print(
            'On macOS, std::thread::scope parks the calling thread and poisons later fork() with SIGTRAP.\n'
            'Use leap_sys::process::scope instead, or if the site can never run before fork(), update\n'
            f'{TABLE} with an explicit reason.',
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
