#!/usr/bin/env python3
"""Tests of outside_reads.py on traces made up here: it has to find what a mark is missing for, whoever did it for the module."""
import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from outside_reads import Leap, judge, parse, unrecorded  # noqa: E402

P, ASKED = Path('/w/p'), Path('/t/asked')
LEAP = Leap(P, Path('/t/home'), ASKED, [Path('/sets/k')], Path('/bin/target/release/leap-elab'), Path('/elan/tc'), Path('/t/tmp'), {'/w/p/A.lean': 'A', '/w/p/B.lean': 'B'})
HASH = 'a' * 64


def trace(**threads):
    """Threads by `tID`, each a list of calls that are given a time in the order of all."""
    at, out = 0, {}
    order = sorted((n, int(t[1:]), c) for t, calls in threads.items() for n, c in calls)
    for n, tid, call in order: out.setdefault(tid, []).append(f'{n}.000000 {call}')
    return {tid: parse('\n'.join(lines)) for tid, lines in out.items()}


def lacking(threads, **marks):
    return {m: less for m, _, less in judge(threads, {m: [f'outside its process: {x}' for x in names] for m, names in marks.items()}, P, ASKED, LEAP) if less}


START = [(1, 'execve("/t/leap", ["leap"], 0x1 /* 9 vars */) = 0'), (2, 'openat(AT_FDCWD</w/p>, "A.lean", O_RDONLY) = 3</w/p/A.lean>'), (9, 'clone(child_stack=NULL, flags=CLONE_CHILD_CLEARTID|SIGCHLD) = 20')]
def end(module, at): return (at, f'openat(AT_FDCWD</w/p>, "/t/asked/{module}", O_WRONLY|O_CREAT, 0666) = 5</t/asked/{module}>')


class OutsideReads(unittest.TestCase):
    def test_leaps_own_need_no_mark(self):
        own = [(10, f'openat(AT_FDCWD</w/p>, "/sets/k/artifacts/{HASH}.oleap", O_RDONLY) = 3'), (11, 'openat(AT_FDCWD</w/p>, "/w/p/A.lean", O_RDONLY) = 3'),
               (11, f'rename("/t/home/.cache/leap/index/{HASH}.20-1712345.tmp", "/t/home/.cache/leap/index/{HASH}") = 0'),
               (11, f'openat(AT_FDCWD</w/p>, "/w/p/.lake/leap/build-1-2/deps/snap/views/{HASH[:16]}.bin.20.37.writing", O_WRONLY|O_CREAT, 0666) = 5'),
               (11, f'statx(AT_FDCWD</w/p>, "/t/home/.cache/leap/snapshots/{HASH}/views/{HASH[:16]}.bin", 0, STATX_ALL, 0x1) = -1 ENOENT (No such file)'),
               (12, 'connect(4<UNIX-STREAM:[7]>, {sa_family=AF_UNIX, sun_path=@"leap-kernel-1-2-3"}, 20) = 0'), (13, 'sendto(4<UNIX-STREAM:[7->8]>, "/etc/passwd", 11, 0, NULL, 0) = 11'), end('A', 14)]
        self.assertEqual(lacking(trace(t10=START, t20=own)), {})

    def test_a_file_needs_a_mark_for_files(self):
        t = trace(t10=START, t20=[(10, 'openat(AT_FDCWD</w/p>, "data", O_RDONLY) = 3'), end('A', 14)])
        self.assertEqual(lacking(t), {'A': [('file', 'openat', '/w/p/data')]})
        self.assertEqual(lacking(t, A=['IO.monoNanosNow']), {'A': [('file', 'openat', '/w/p/data')]})
        self.assertEqual(lacking(t, A=['IO.FS.Handle.mk']), {})

    def test_another_modules_source_and_leaps_other_files_need_one(self):
        for path in ('/w/p/B.lean', '/proc/self/environ', '/dev/shm/x', '/t/home/.cache/leap/secret', '/elan/tc/lib/lean/Init.olean', '/bin/target/data', '/w/p/.lake/leap/plan.json'):
            with self.subTest(path): self.assertIn('A', lacking(trace(t10=START, t20=[(10, f'openat(AT_FDCWD</w/p>, "{path}", O_RDONLY) = 3'), end('A', 14)])))

    def test_threads_and_failed_accesses_count(self):
        t = trace(t10=START, t20=[(10, 'clone3({flags=CLONE_VM|CLONE_THREAD}, 88) = 21'), end('A', 14)], t21=[(11, 'openat(AT_FDCWD</w/p>, "none", O_RDONLY) = -1 ENOENT (No such file)')])
        self.assertEqual(lacking(t), {'A': [('file', 'openat', '/w/p/none')]})

    def test_a_program_is_charged_to_the_builder(self):
        t = trace(t10=START, t20=[(10, 'vfork() = 30'), end('A', 14)], t30=[(11, 'execve("/usr/bin/cat", ["cat", "data"], 0x1 /* 9 vars */) = 0'), (12, 'openat(AT_FDCWD</w/p>, "data", O_RDONLY) = 3')])
        self.assertEqual({k for k, *_ in lacking(t)['A']}, {'program'})
        self.assertIn('A', lacking(t, A=['IO.FS.Handle.read']))
        self.assertEqual(lacking(t, A=['IO.Process.spawn']), {})

    def test_sockets_count(self):
        for call in ('socket(AF_INET, SOCK_DGRAM, 0) = 4<UDP:[7]>', 'connect(4<UNIX-STREAM:[7]>, {sa_family=AF_UNIX, sun_path=@"other"}, 9) = 0', 'connect(4<UNIX-STREAM:[7]>, {sa_family=AF_UNIX, sun_path="/run/x"}, 9) = 0'):
            with self.subTest(call): self.assertIn('A', lacking(trace(t10=START, t20=[(10, call), end('A', 14)]), A=['IO.FS.Handle.mk']))

    def test_what_a_process_did_counts_for_its_later_modules_and_not_for_earlier_ones(self):
        t = trace(t10=START, t20=[end('A', 11), (12, 'openat(AT_FDCWD</w/p>, "data", O_RDONLY) = 3'), end('B', 14)])
        self.assertEqual(set(lacking(t)), {'B'})

    def test_what_was_done_before_the_fork_counts(self):
        t = trace(t10=[*START[:2], (3, 'openat(AT_FDCWD</w/p>, "data", O_RDONLY) = 3'), START[2]], t20=[end('A', 14)])
        self.assertEqual(set(lacking(t)), {'A'})
        t = trace(t10=[(0, 'openat(AT_FDCWD</w/p>, "data", O_RDONLY) = 3'), *START], t20=[end('A', 14)])
        self.assertEqual(lacking(t), {}, 'what was done before a program was started is gone')

    def test_every_elaborated_module_needs_its_record(self):
        rows = [{'module': 'A', 'status': 'built', 'artifact': 'x'}, {'module': 'B', 'status': 'built', 'artifact': 'y', 'cached': True}, {'module': 'C', 'status': 'failed'}]
        self.assertEqual(unrecorded(rows, {'A': {'of': {'artifact': 'x'}}}), ([], []))
        self.assertEqual(unrecorded(rows, {}), (['A'], []))
        self.assertEqual(unrecorded(rows, {'A': {'of': {'artifact': 'old'}}, 'B': {'of': {'artifact': 'y'}}}), (['A'], ['B']))


if __name__ == '__main__':
    unittest.main()
