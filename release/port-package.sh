#!/usr/bin/env bash
# Package exactly what checked Mathlib on this runner. No release write permission here.
set -euo pipefail
export COPYFILE_DISABLE=1
case "$RUNNER_OS/$RUNNER_ARCH/$(uname -m)" in
  Linux/X64/x86_64) target=x86_64-unknown-linux-gnu ;;
  Linux/ARM64/aarch64) target=aarch64-unknown-linux-gnu ;;
  macOS/ARM64/arm64) target=aarch64-apple-darwin ;;
  *) echo "Unexpected platform" >&2; exit 1 ;;
esac
version=$(sed 's/.*:v//' leap/lean-meta/lean-toolchain)
root=$RUNNER_TEMP/leap
out=$RUNNER_TEMP/out
mkdir -p "$root/bin" "$root/elan/toolchains/leanprover--lean4---v$version" "$out"
# The build is finished. Move the inputs instead of keeping a second unpacked toolchain.
rm "$RUNNER_TEMP/set.tar.zst"
mv "$HOME/deps/leap/set" "$root/toolchain"
mv leap/target/release/{leap-elab,native} "$root/bin/"
ln -s leap-elab "$root/bin/leap"
test -x "$root/bin/leap"
test -s "$root/toolchain/modules.txt"
# Verify the manual layout without the build's cache or its explicit toolchain path.
(
  export PATH="$root/bin:$PATH" LEAP_NO_CACHE_FETCH=1
  probe="$RUNNER_TEMP/probe"
  unset ELAN_HOME LEAP_TOOLCHAIN LEAP_BUILD_CACHE XDG_CACHE_HOME LEAN_PATH LEAP_LEAN_PATH
  mkdir "$probe"
  cp leap/lean-meta/lean-toolchain "$probe/"
  cd "$probe"
  printf 'name = "Probe"\n[[lean_lib]]\nname = "Probe"\n' > lakefile.toml
  printf 'import Std\ntheorem probe (n : Nat) : n < n + 1 := by omega\n' > Probe.lean
  printf 'import Probe\nexample : 2 < 3 := probe 2\n' > Check.lean
  HOME="$probe" leap build --offline --no-olean -j 1 +Probe
  HOME="$probe" leap lean Check.lean
)
python3 -B - "$root" "$HOME/.elan/toolchains/leanprover--lean4---v$version" "$target" <<'PY'
import json, shutil, subprocess, sys
from pathlib import Path
sys.path.insert(0, "release")
import licenses
root, stock = map(Path, sys.argv[1:3])
target = sys.argv[3]
def rust(*cmd):
    return subprocess.run(cmd, cwd="leap", stdout=subprocess.PIPE, text=True, check=True).stdout
for name in ("LICENSE", "NOTICE"):
    shutil.copyfile(name, root / name)
shutil.copyfile(stock / "LICENSES", root / "LICENSES")
third = root / "third-party"
shutil.copytree("release/third-party", third)
docs = Path(rust("rustc", "--print", "sysroot").strip()) / "share/doc/rust"
(third / "rust").mkdir()
for name in ("COPYRIGHT.html", "COPYRIGHT-library.html"):
    shutil.copyfile(docs / name, third / "rust" / name)
shutil.copytree(docs / "licenses", third / "rust/licenses")
crates = licenses.linked(json.loads(rust("cargo", "metadata", "--locked", "--format-version", "1",
                                         "--filter-platform", target)))
rows = licenses.crates({"leap": crates}, third / "crates")
(third / "README.md").write_text("The Rust crates linked into leap-elab, unmodified:\n\n"
                                 "| Crate | Version | License | Linked into | Source |\n|---|---|---|---|---|\n" + rows)
if unknown := licenses.embedded((root / "bin/leap-elab").read_bytes()) - {f"{c['name']}-{c['version']}" for c in crates}:
    sys.exit(f"leap-elab has crates the lock file does not: {sorted(unknown)}")
PY
tar -C "$RUNNER_TEMP" -cf - leap | zstd -q -T0 -9 -o "$out/leap.tar.zst"
tar -C "$HOME/.cache/leap" -cf - artifacts index modules | zstd -q -T0 -9 -o "$out/mathlib.tar.zst"
