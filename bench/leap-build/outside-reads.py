#!/usr/bin/env python3
"""outside-reads.py LEAP PROJECT [TARGET...]: whether the records of what modules asked for (LEAP_ASKED) say of each module that
reached outside its process that it did. PROJECT's targets are built from nothing under strace, with a cache of their own, and
each access to a file, each program started and each socket is held against the record of the module that the process was
elaborating: what isn't leap's own needs a mark `outside its process`. It names no function of Lean's: a way out that leap
doesn't know shows as an access without a mark.

A process elaborates its modules one after another and writes each one's record at its end; what it did before counts for all
of them, and so does what the processes it was forked from did before the fork, back to where a program was started."""
import json, os, re, subprocess, sys, tempfile
from collections import Counter, defaultdict
from pathlib import Path

LEAP, PROJECT, TARGETS = os.path.realpath(sys.argv[1]), Path(sys.argv[2]).resolve(), sys.argv[3:]
VERBOSE = 'OUTSIDE_READS' in os.environ
TOOLCHAINS = (Path.home() / '.cache/leap/toolchains').resolve(strict=True)
CALL = re.compile(r'^(\d+\.\d+) (\w+)\((.*)\)\s+= (-?\d+|0x[0-9a-f]+|\?)(?: (\w+))?')
QUOTED = re.compile(r'(AT_FDCWD(?:<[^>]*>)?|\d+(?:<[^>]*>)?)?(?:, )?"((?:[^"\\]|\\.)*)"')
SOCKETS = {'connect', 'bind', 'sendto', 'sendmsg', 'accept', 'accept4', 'listen'}
NETWORK = SOCKETS | {'socket', 'socketpair', 'recvfrom', 'recvmsg', 'recvmmsg', 'sendmmsg', 'getsockopt', 'setsockopt', 'getsockname', 'getpeername', 'shutdown'}
FORKS = {'clone', 'clone3', 'fork', 'vfork'}


def trace(work):
    """The build's calls, by thread: (time, call, arguments, result)."""
    env = dict(os.environ, HOME=str(work / 'home'), LEAP_ASKED=str(work / 'asked'), TMPDIR=str(work / 'tmp'),
               ELAN_HOME=os.environ.get('ELAN_HOME', os.path.expanduser('~/.elan')))
    for d in ('home/.cache/leap', 'tmp', 'calls'): (work / d).mkdir(parents=True)
    (work / 'home/.cache/leap/toolchains').symlink_to(TOOLCHAINS)
    # The name by which the binary is the user's command.
    (work / 'leap').symlink_to(LEAP)
    run = subprocess.run(['strace', '-ff', '-ttt', '-yy', '-s', '4096', '-e', 'trace=%file,%process,%network', '-e', 'signal=none', '-o', work / 'calls/t',
                          work / 'leap', 'build', *TARGETS], cwd=PROJECT, env=env, capture_output=True, text=True)
    (work / 'build.log').write_text(run.stdout + run.stderr)
    threads = {}
    for f in (work / 'calls').iterdir():
        calls = [(float(m[1]), m[2], m[3], m[4]) for m in map(CALL.match, f.read_text(errors='replace').splitlines()) if m]
        threads[int(f.name.split('.')[1])] = calls
    return run.returncode, threads


def processes(threads):
    """Each thread's process, and each process's parent with the time of the fork."""
    made = {}
    for tid, calls in threads.items():
        for at, call, args, result in calls:
            if call in FORKS and result.isdigit() and int(result): made[int(result)] = (tid, 'CLONE_THREAD' in args, at)
    def process(tid):
        while tid in made and made[tid][1]: tid = made[tid][0]
        return tid
    return process, {tid: (process(by), at) for tid, (by, thread, at) in made.items() if not thread}


def paths(call, args):
    """The files that a call names, made absolute."""
    if call in NETWORK:
        yield from re.findall(r'sun_path="(/[^"]*)"', args)
        return
    if call in FORKS or call in ('exit', 'exit_group', 'wait4', 'waitid', 'kill', 'tgkill'): return
    # The first string is the file that is run or read as a link, the others are arguments and the answer. A link's own is the last.
    named = QUOTED.findall(args)
    for at, path in named[:1] if call in ('execve', 'readlink', 'readlinkat') else named[1:] if call in ('symlink', 'symlinkat') else named:
        base = at.split('<', 1)[1][:-1] if '<' in at else str(PROJECT)
        yield os.path.normpath(os.path.join(base, path.encode().decode('unicode_escape'))) if path else base


def listed(record):
    """A record's marks: five tables of hashes, each after its length, and then the rest as JSON."""
    data, at = record.read_bytes(), 0
    for _ in range(5): at += 8 + 8 * int.from_bytes(data[at:at + 8], 'little')
    return json.loads(data[at:])['listed']


def main():
    with tempfile.TemporaryDirectory(prefix='outside-reads.') as work:
        work = Path(work).resolve()
        code, threads = trace(work)
        if code: print((work / 'build.log').read_text()[-3000:])
        if not (PROJECT / '.lake/leap/plan.json').exists(): sys.exit(f'the build made no plan (exit {code})')
        process, parents = processes(threads)
        toolchain = subprocess.run(['lean', '--print-prefix'], cwd=PROJECT, capture_output=True, text=True, check=True).stdout.strip()
        own = [str(p) for p in (work / 'home', TOOLCHAINS, *(t.resolve() for t in TOOLCHAINS.iterdir()), work / 'asked', work / 'leap', PROJECT / '.lake/leap',
                                Path(LEAP).parent.parent, Path(toolchain), Path('/proc'), Path('/sys/fs/cgroup'), Path('/sys/devices/system'), Path('/sys/kernel/mm'),
                                Path('/dev/shm'), Path('/dev/null'), Path('/dev/urandom'), Path('/lib'), Path('/usr/lib'), Path('/etc/ld.so.cache'), Path('/etc/ld.so.preload'))]
        plan = json.loads((PROJECT / '.lake/leap/plan.json').read_text())['modules']
        sources = {os.path.realpath(m['file']): m['name'] for m in plan if m.get('file')}
        # leap looks at the directories above what is its own, and makes temporary ones by its name.
        above = {str(d) for f in [*own, *sources] for d in Path(f).parents}
        def leaps(path): return path in above or path.startswith(f'{work}/tmp/leap-') or any(path == p or path.startswith(p + '/') for p in own)
        reached, ends, starts = defaultdict(list), defaultdict(list), defaultdict(float)
        for tid, calls in threads.items():
            for at, call, args, result in calls:
                if call == 'execve' and result == '0': starts[process(tid)] = max(starts[process(tid)], at); continue
                if call in SOCKETS and 'AF_UNIX' not in args and 'UNIX' not in args: reached[process(tid)].append((at, call, args[:80]))
                for path in paths(call, args):
                    parent, name = os.path.split(path)
                    if parent == str(work / 'asked'):
                        if not name.startswith(('base-', '.base-')): ends[process(tid)].append((at, name))
                    elif not leaps(path):
                        reached[process(tid)].append((at, call, path))
        missing, marked, plain, accesses = [], 0, 0, Counter()
        for pid, done in ends.items():
            seen = set()
            for end, module in sorted(done):
                if module in seen: continue
                seen.add(module)
                before, p, until = [], pid, end
                while True:
                    # What builds the modules reads all their sources before it forks a process for one.
                    before += [x for x in reached[p] if starts[p] < x[0] < until and (p == pid or os.path.realpath(x[2]) not in sources)]
                    if p not in parents or starts[p]: break
                    p, until = parents[p]
                outside = {(call, path) for _, call, path in before if sources.get(os.path.realpath(path)) != module}
                marks = listed(work / 'asked' / module)
                if VERBOSE: print(f'  {module}:', '; '.join(sorted(m for m in marks if not m.startswith('entries of '))))
                if any(m.startswith('outside its process') for m in marks): marked += 1
                elif outside: missing.append((module, sorted(outside)))
                else: plain += 1
                accesses.update(outside)
        print(f'build exit {code}; {marked + plain + len(missing)} modules: {marked} marked, {plain} that reached nothing, {len(missing)} without a mark that reached something')
        for module, outside in missing[:20]: print(f'  {module}: ' + '; '.join(f'{c} {p}' for c, p in outside[:6]))
        if VERBOSE:
            for (call, path), n in accesses.most_common(60): print(f'  {n:5} {call} {path}')
        if missing or code or not marked + plain: sys.exit(1)


if __name__ == '__main__':
    main()
