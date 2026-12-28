#!/usr/bin/env python3
"""outside_reads.py LEAP PROJECT [ARGUMENT...]: whether the records of what modules asked for (LEAP_ASKED) say of each module that
reached outside its process that it did. PROJECT is built from nothing under strace (`leap build ARGUMENT...`), with a cache of
its own, and each access to a file, each program started and each socket is held against the marks of the module that the
process was elaborating. What isn't leap's own needs a mark of its kind: a program needs one for programs, a file one for files.
The kinds are the only names of Lean's functions here: a way out that leap doesn't know shows as an access without a mark.

A process elaborates its modules one after another and writes each one's record at its end; what it did before counts for all
of them. So does what its children did, up to that end, and the processes it was forked from, back to where a program was
started. No module's Lean code runs in those: there the wider list of leap's own accesses holds (`Leap.above`). Every module that the build
says was elaborated needs a record, of that artifact.

What strace doesn't show isn't seen: the clocks and the environment. OUTSIDE_READS=1 prints each module's marks."""
import json, os, re, subprocess, sys, tempfile
from collections import defaultdict
from pathlib import Path

CALL = re.compile(r'^(\d+\.\d+) (\w+)\((.*)\)\s+= (-?\d+|0x[0-9a-f]+|\?)')
QUOTED = re.compile(r'(AT_FDCWD(?:<[^>]*>)?|\d+(?:<[^>]*>)?)?(?:, )?"((?:[^"\\]|\\.)*)"')
FORKS = {'clone', 'clone3', 'fork', 'vfork'}
ENDS = {'exit', 'exit_group', 'wait4', 'waitid', 'kill', 'tgkill', 'tkill', 'pidfd_send_signal'}
NETWORK = {'socket', 'socketpair', 'connect', 'bind', 'listen', 'accept', 'accept4', 'sendto', 'sendmsg', 'sendmmsg', 'recvfrom', 'recvmsg', 'recvmmsg',
           'getsockopt', 'setsockopt', 'getsockname', 'getpeername', 'shutdown'}
# Which marks account for an access of a kind, by how they begin.
KINDS = {'program': ('IO.Process.', 'C code'), 'socket': ('Std.', 'C code'),
         'file': ('IO.FS.', 'IO.Prim.', 'System.FilePath.', 'IO.Process.', 'IO.currentDir', 'Lean.', 'Std.', 'C code')}
H = '[0-9a-f]{64}'


class Leap:
    """leap's own accesses, in the processes that elaborate modules (`builder`) and in those they were forked from (`above`)."""

    def __init__(self, project, home, asked, sets, exe, toolchain, tmp, sources):
        p, h, a = map(re.escape, (str(project), str(home), str(asked)))
        s = '|'.join(re.escape(str(x)) for x in sets)
        view = r'/views/[0-9a-f]{16}\.bin(\.\d+\.\d+\.writing)?'  # What a module's imports show of the dependencies, by the hash of these.
        self.builder_files = re.compile('|'.join((
            rf'{p}/\.lake/leap/build-[\w-]+/deps/snap{view}', rf'{h}/\.cache/leap/snapshots/{H}{view}',
            rf'({s})/artifacts/{H}\.oleap', rf'{h}/\.cache/leap/(index/{H}(\.\d+-\d+\.tmp)?|artifacts/{H}\.oleap|modules/{H}(\.\S+)?)',
            rf'{p}/\.lake/leap/build-[\w-]+/(artifacts|lanes)(/.*)?', rf'{a}(/.*)?', r'/proc/thread-self|/proc/self/task|/proc/sys/vm/max_map_count|/dev/null',
            rf'{re.escape(str(exe.parent))}/native/[0-9a-f]+\.so')))
        self.above_dirs = [f'{d}/' for d in (project / '.lake/leap', home / '.cache/leap', asked, exe.parent.parent, toolchain, tmp / 'leap-', '/proc', '/sys/fs/cgroup',
                           '/sys/devices/system', '/sys/kernel/mm', '/dev', '/lib', '/usr/lib', '/etc/ld.so.', *sets)]
        self.above_dirs = [d.replace('leap-/', 'leap-').replace('ld.so./', 'ld.so.') for d in self.above_dirs]
        self.sources = sources
        self.parents = {str(d) for f in (project / '.lake/leap', home / '.cache/leap', asked, exe, *sets, *sources) for d in Path(f).parents}

    def place(self, call, path):
        """A directory above leap's own, made or resolved."""
        return path in self.parents and call in ('readlink', 'readlinkat', 'statx', 'stat', 'lstat', 'newfstatat', 'mkdir', 'mkdirat', 'getcwd')

    def builder(self, call, path, module):
        return bool(self.builder_files.fullmatch(path)) or self.place(call, path) or call == 'getcwd' or self.sources.get(path) == module

    def above(self, call, path):
        """leap reads the sources of all modules before it forks: they are part of each module's key."""
        return self.place(call, path) or path in self.sources or any(f'{path}/'.startswith(d) or path.startswith(d) for d in self.above_dirs)


def paths(call, args, project):
    """The files that a call names, made absolute."""
    if call in FORKS or call in ENDS or call in NETWORK: return
    # The first string is the file that is run or read as a link, the others are arguments and the answer. A link's own is the last.
    named = QUOTED.findall(args)
    if call in ('execve', 'execveat', 'readlink', 'readlinkat'): named = named[:1]
    elif call in ('symlink', 'symlinkat'): named = named[1:]
    for at, path in named:
        base = at.split('<', 1)[1][:-1] if '<' in at else str(project)
        yield os.path.normpath(os.path.join(base, path.encode().decode('unicode_escape', 'replace'))) if path else base


def parse(text):
    return [(float(m[1]), m[2], m[3], m[4]) for m in map(CALL.match, text.splitlines()) if m]


def accesses(threads, project):
    """By process, its accesses (time, kind, call, path), and each process's parent with the time of the fork, and when it last started a program."""
    made = {}
    for tid, calls in threads.items():
        for at, call, args, result in calls:
            if call in FORKS and result.isdigit() and int(result): made[int(result)] = (tid, 'CLONE_THREAD' in args, at)

    def process(tid):
        while tid in made and made[tid][1]: tid = made[tid][0]
        return tid
    done, starts = defaultdict(list), defaultdict(float)
    for tid, calls in threads.items():
        p = process(tid)
        for at, call, args, result in calls:
            if call in ('execve', 'execveat') and result == '0': starts[p] = max(starts[p], at)
            if call in NETWORK:
                # leap's kernel listens at an abstract name of its own.
                if re.search(r'sun_path=@"leap-', args) or 'UNIX-STREAM:[' in args.split(',')[0] and call != 'connect': continue
                if call == 'socket' and 'AF_UNIX' in args or call == 'socketpair': continue
                done[p].append((at, 'socket', call, args[:90])); continue
            for path in paths(call, args, project): done[p].append((at, 'program' if call.startswith('execve') else 'file', call, path))
    return done, {tid: (process(by), at) for tid, (by, thread, at) in made.items() if not thread}, starts


def judge(threads, marks, project, asked, leap):
    """The modules by whose record each stands: (module, what it reached that isn't leap's, what of that has no mark)."""
    done, parents, starts = accesses(threads, project)
    ends = defaultdict(dict)
    for p, events in done.items():
        for at, _, call, path in events:
            where, name = os.path.split(path)
            if where == str(asked) and call in ('openat', 'open', 'creat') and not name.startswith(('base-', '.base-')): ends[p].setdefault(name, at)
    children = defaultdict(list)
    for child, (p, at) in parents.items(): children[p].append((child, at))

    def below(p, until):
        """What the processes under P did, but for those that build modules themselves: all of it is for the program that P started, or P's own."""
        for child, at in children[p]:
            if at >= until or child in ends: continue
            for t, kind, call, path in done[child]:
                if t < until: yield 'program' if starts[child] and t >= starts[child] else kind, call, path
            yield from below(child, until)
    found = []
    for p, modules in ends.items():
        for module, end in modules.items():
            outside = {(kind, call, path) for at, kind, call, path in done[p] if starts[p] < at < end and not leap.builder(call, path, module)}
            outside |= {(kind, call, path) for kind, call, path in below(p, end) if not leap.builder(call, path, module)}
            q = p
            while not starts[q] and q in parents:
                q, until = parents[q]
                outside |= {(kind, call, path) for at, kind, call, path in done[q] if starts[q] < at < until and not leap.above(call, path)}
            names = [m.split(': ', 1)[1] for m in marks.get(module, ()) if m.startswith('outside its process')]
            found.append((module, sorted(outside), sorted(x for x in outside if not any(n.startswith(KINDS[x[0]]) for n in names))))
    return found


def record(file):
    """A record's marks and what it is of: five tables of hashes, each after its length, and then the rest as JSON."""
    data, at = file.read_bytes(), 0
    for _ in range(5): at += 8 + 8 * int.from_bytes(data[at:at + 8], 'little')
    return json.loads(data[at:])


def unrecorded(rows, records):
    """The modules that a build's rows say were elaborated and that have no record of their artifact, and records of others."""
    built = {r['module']: r.get('artifact') for r in rows if r['status'] == 'built' and not r.get('cached') and not r.get('olean')}
    return sorted(m for m, artifact in built.items() if records.get(m, {}).get('of', {}).get('artifact') != artifact), sorted(set(records) - set(built))


def main():
    exe, project, arguments = Path(os.path.realpath(sys.argv[1])), Path(sys.argv[2]).resolve(), sys.argv[3:]
    toolchains = (Path.home() / '.cache/leap/toolchains').resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix='outside-reads.') as work:
        work = Path(work).resolve()
        for d in ('home/.cache/leap', 'tmp', 'calls'): (work / d).mkdir(parents=True)
        (work / 'home/.cache/leap/toolchains').symlink_to(toolchains)
        (work / 'leap').symlink_to(exe)  # The name by which the binary is the user's command.
        env = dict(os.environ, HOME=str(work / 'home'), LEAP_ASKED=str(work / 'asked'), TMPDIR=str(work / 'tmp'), ELAN_HOME=os.environ.get('ELAN_HOME', os.path.expanduser('~/.elan')))
        run = subprocess.run(['strace', '-ff', '-ttt', '-yy', '-s', '4096', '-e', 'trace=%file,%process,%network', '-e', 'signal=none', '-o', work / 'calls/t',
                              work / 'leap', 'build', *arguments], cwd=project, env=env, capture_output=True, text=True)
        if run.returncode: sys.exit(f'{(run.stdout + run.stderr)[-3000:]}\nthe build failed ({run.returncode})')
        threads = {int(f.name.split('.')[1]): parse(f.read_text(errors='replace')) for f in (work / 'calls').iterdir()}
        toolchain = Path(subprocess.run(['lean', '--print-prefix'], cwd=project, capture_output=True, text=True, check=True).stdout.strip())
        plan = json.loads((project / '.lake/leap/plan.json').read_text())['modules']
        sources = {os.path.realpath(m['file']): m['name'] for m in plan if m.get('file')}
        leap = Leap(project, work / 'home', work / 'asked', [toolchains, *(t.resolve() for t in toolchains.iterdir())], exe, toolchain, work / 'tmp', sources)
        records = {f.name: record(f) for f in (work / 'asked').iterdir() if not f.name.startswith(('base-', '.base-'))}
        marks = {m: r['listed'] for m, r in records.items()}
        found = judge(threads, marks, project, work / 'asked', leap)
        rows = [json.loads(l) for l in (project / '.lake/leap/build/status.jsonl').read_text().splitlines()]
        lacking, extra = unrecorded(rows, records)
    if 'OUTSIDE_READS' in os.environ:
        for module, *_ in sorted(found): print(f'  {module}:', '; '.join(sorted(m for m in marks[module] if not m.startswith('entries of '))))
        # What the check would say without the marks: what it can find.
        print('without marks: ' + ' '.join(sorted(m for m, outside, _ in found if outside)))
    missing = [(m, less) for m, _, less in found if less]
    print(f'{len(found)} modules: {sum(bool(o) for _, o, _ in found)} that reached outside, {len(missing)} of them without a mark for it; {len(lacking)} without a record, {len(extra)} records too many')
    for module, less in missing[:20]: print(f'  {module}: ' + '; '.join(' '.join(x) for x in less[:6]))
    if missing or lacking or extra or not found: sys.exit(f'without a record: {lacking[:9]}, too many: {extra[:9]}' if lacking or extra else 1)


if __name__ == '__main__':
    main()
