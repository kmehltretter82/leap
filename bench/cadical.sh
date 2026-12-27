#!/usr/bin/env bash
# cadical.sh SET PREVIOUS: cadical, the SAT solver `bv_decide` runs, in the toolchain set SET as SET/bin/cadical (and
# SET/bin/cadical.commit, the source commit), where `bv_decide` finds it beside the runtime's `IO.appPath`, SET/bin/lean,
# as in stock's installation. Built from cadical's source at the revision stock Lean's toolchain builds (CMakeLists.txt:
# rel-3.0.1) with its flags (src/cadical.mk), or copied from the set PREVIOUS when PREVIOUS has that commit's. Fails if
# the pinned tag or built binary does not match the stock Lean toolchain's `bin/cadical --version`.
set -euo pipefail
set=$1 previous=$2
tag=rel-3.0.1 commit=c60730422e758ef1cebe7aeddf2dda31c996bf04
repo=$(dirname "$(readlink -f "$0")")/..
elan=${ELAN_HOME:-$HOME/.elan}
lean_toolchain=$(tr -d '\r\n' < "$repo/leap/lean-meta/lean-toolchain")
stock_cadical=$elan/toolchains/leanprover--lean4---v${lean_toolchain#leanprover/lean4:v}/bin/cadical
[ -x "$stock_cadical" ] || { echo "cadical.sh: stock Lean's cadical not found at $stock_cadical" >&2; exit 1; }
stock_version=$("$stock_cadical" --version)
[ "$tag" = "rel-$stock_version" ] || {
  echo "cadical.sh: tag $tag does not match stock Lean ($lean_toolchain) cadical $stock_version" >&2
  exit 1
}
while read -r patch _; do
  [ -n "$patch" ] || continue
  patch_cadical=$elan/toolchains/leanprover--lean4---v$patch/bin/cadical
  [ -x "$patch_cadical" ] || continue
  patch_version=$("$patch_cadical" --version)
  [ "$patch_version" = "$stock_version" ] || {
    echo "cadical.sh: stock Lean v$patch cadical $patch_version differs from $lean_toolchain cadical $stock_version" >&2
    exit 1
  }
done < <(awk '!/^[[:space:]]*(#|$)/ {print $1}' "$repo/leap/lean-meta/lean-patches.tsv")
mkdir -p "$set/bin"
# The build runs in the clone: SET as an absolute path.
set=$(cd "$set" && pwd)
if [ "$(cat "$previous/bin/cadical.commit" 2> /dev/null)" = "$commit" ] &&
   [ -x "$previous/bin/cadical" ] &&
   [ "$("$previous/bin/cadical" --version 2> /dev/null)" = "$stock_version" ]; then
  cp "$previous/bin/cadical" "$set/bin/cadical"
  echo "$commit" > "$set/bin/cadical.commit"
  exit 0
fi
src=$(mktemp -d)
trap 'rm -rf "$src"' EXIT
git clone --quiet --depth 1 --branch "$tag" https://github.com/arminbiere/cadical "$src/cadical"
got=$(git -C "$src/cadical" rev-parse HEAD)
[ "$got" = "$commit" ] || { echo "cadical.sh: $tag is $got, not $commit" >&2; exit 1; }
cd "$src/cadical"
# src/cadical.mk: every C++ source but the model-based tester's and every C source, `-O3 -DNDEBUG -DNBUILD`, with the
# toolchain's `-DNCLOSEFROM`.
jobs=$(nproc 2>/dev/null || sysctl -n hw.ncpu)
ls src/*.cpp | grep -v mobical | xargs -P "$jobs" -I{} sh -c \
  'c++ -std=c++11 -O3 -DNDEBUG -DNBUILD -DNCLOSEFROM -c "$1" -o "$(basename "$1" .cpp).o"' _ {}
shopt -s nullglob
c_sources=(src/*.c)
if [ "${#c_sources[@]}" -gt 0 ]; then
  printf '%s\n' "${c_sources[@]}" | xargs -P "$jobs" -I{} sh -c \
    'c++ -x c -O3 -DNDEBUG -DNBUILD -DNCLOSEFROM -c "$1" -o "$(basename "$1" .c).o"' _ {}
fi
c++ -o "$set/bin/cadical" *.o
built_version=$("$set/bin/cadical" --version)
[ "$built_version" = "$stock_version" ] || {
  rm -f "$set/bin/cadical"
  echo "cadical.sh: built cadical $built_version, expected stock Lean's $stock_version" >&2
  exit 1
}
echo "$commit" > "$set/bin/cadical.commit"
