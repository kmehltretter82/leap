"""Build a temporary LeapMeta runtime over the Lean core this checkout built.

The release comparison still builds both modules afresh against the original
core. Only its checked output can be packaged by leap-seed.sh.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

names = ['LeapMeta.CompilerWorklists', 'LeapMeta']


def module(meta, name):
    # These two headers contain only ordinary imports. Match Leap's parse_imports,
    # including the implicit public and public meta imports of Init.
    path = meta / (name.replace('.', '/') + '.lean')
    lines = path.read_text().splitlines()
    if lines[0] != 'module':
        sys.exit(f'Unexpected module header in {path}')
    imports = [dict(module='Init', importAll=False, isExported=True, isMeta=m) for m in (False, True)]
    for line in lines[1:]:
        line = line.strip()
        if not line:
            continue
        if line.startswith('/-') or line == 'public section':
            break
        match = re.fullmatch(r'(public )?(meta )?import (all )?([\w.]+)', line)
        if not match:
            sys.exit(f'Unrecognized import {line} in {path}')
        imports.append(dict(module=match[4], importAll=bool(match[3]),
                            isExported=bool(match[1]), isMeta=bool(match[2])))
    return dict(name=name, file=str(path), package=None, module=True, imports=imports,
                settings=[], precompile=False)


def check(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    if [r['module'] for r in rows] != names:
        sys.exit(f'Unexpected support module list in {path}')
    for row in rows:
        if (row['status'] != 'built' or row.get('onStandIns') is not False
                or any(row.get(k) for k in ('cached', 'standIn', 'olean', 'waiting'))
                or not re.fullmatch('[a-f0-9]{64}', row.get('artifact') or '')):
            sys.exit(f"Source build failed for {row['module']}: {row.get('reason') or path}")
    return dict(zip(names, (r['artifact'] for r in rows)))


def bootstrap(tree, binary, base, out):
    meta = tree / 'leap/lean-meta'
    pin = (meta / 'lean-toolchain').read_text().strip()
    match = re.fullmatch(r'leanprover/lean4:v(\d+\.\d+\.\d+)', pin)
    if not match:
        sys.exit(f'Unexpected bootstrap target {pin}')
    version = match[1]
    sysroot = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan')) / f'toolchains/leanprover--lean4---v{version}'
    out.mkdir()
    plan = out / 'plan.json'
    plan.write_text(json.dumps(dict(leanVersion=version, targets=[], env=[], natives=[], leapOnly=True,
                                    modules=[module(meta, name) for name in names])))
    build, seed = out / 'build', out / 'set'
    env = dict(os.environ, LEAP_NO_CACHE_FETCH='1', LEAP_BUILD_LANES='1')
    for key in ('LEAP_TOOLCHAIN', 'LEAP_BUILD_CHECKPOINTS', 'LEAP_LEAN_PATH', 'LEAP_BOOTSTRAP_LOCAL_SPECIALIZATIONS'):
        env.pop(key, None)
    # Use one coherent set of bootstrap images. Import declarations from the
    # rebuilt core, but regenerate private specializations in these two modules.
    initial = dict(env, LEAP_BOOTSTRAP_LOCAL_SPECIALIZATIONS='1',
                   LEAP_LEAN_PATH=f"{sysroot}/lib/lean:{meta / '.lake/build/lib/lean'}")
    subprocess.run([binary, 'build', '--plan', plan, base, build, '--no-user-cache', 'LeapMeta'],
                   env=initial, cwd=meta, check=True)
    records = check(build / 'status.jsonl')
    subprocess.run([binary, 'deps-set', build, base, seed], env=env, cwd=meta, check=True)
    expected = dict(line.split() for line in (base / 'modules.txt').read_text().splitlines())
    if expected.keys() & records.keys():
        sys.exit('Expected the core without LeapMeta')
    expected.update(records)
    rows = (seed / 'modules.txt').read_text().splitlines()
    if len(rows) != len(expected) or dict(line.split() for line in rows) != expected:
        sys.exit('Unexpected temporary runtime manifest')
    key = subprocess.check_output([sys.executable, '-B', 'bench/leapmeta-key.py', 'rev', 'HEAD'], cwd=tree)
    (seed / 'leapmeta-key').write_bytes(key)
    (seed / 'bin').mkdir(exist_ok=True)
    shutil.copy2(sysroot / 'bin/cadical', seed / 'bin/cadical')
    subprocess.run([binary, 'native-env'], env=dict(env, LEAP_TOOLCHAIN=str(seed)), cwd=meta, check=True)


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    bootstrap(root, root / 'leap/target/release/leap-elab', Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
