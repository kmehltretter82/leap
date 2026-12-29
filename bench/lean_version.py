"""The Lean version leap targets, from its one source, leap/lean-meta/lean-toolchain: TOOLCHAIN (leanprover/lean4:vX.Y.Z
or leanprover/lean4-nightly:nightly-YYYY-MM-DD), VERSION, ELAN (elan's directory name) and LEAN (`lean` under ~/.elan)."""
from pathlib import Path

TOOLCHAIN = (Path(__file__).resolve().parent.parent / 'leap/lean-meta/lean-toolchain').read_text().strip()
if TOOLCHAIN.startswith('leanprover/lean4:v'):
    VERSION = TOOLCHAIN.removeprefix('leanprover/lean4:v')
    ELAN = f'leanprover--lean4---v{VERSION}'
else:
    VERSION = TOOLCHAIN.split(':', 1)[-1]
    ELAN = TOOLCHAIN.replace('/', '--').replace(':', '---')
LEAN = Path.home() / '.elan/toolchains' / ELAN / 'bin/lean'
