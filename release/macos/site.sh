#!/usr/bin/env bash
# release/macos/site.sh RELEASE SITE: the release build RELEASE (release/build.sh's output) as a release site at SITE,
# laid out as install.sh reads it (SITE/release/tags.txt, SITE/download/TAG/), so that the binary cache's scripts
# install it before it is published. Prints the TAG it has there, X.Y-999.0.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
abs_path() { python3 -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$1"; }
sha256_sum() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum "$@"
  else
    shasum -a 256 "$@"
  fi
}
release=$(abs_path "$1") site=$(abs_path "$2")
(cd "$release" && shasum -a 256 -c SHA256SUMS > /dev/null)
field() { python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$release/metadata.json" "$1"; }
revision=$(field revision) platform=$(field platform) lean=$(field toolchain | sed 's/^leanprover\/lean4:v//')
patches=()
while IFS= read -r p; do
  [ -n "$p" ] && patches+=("$p")
done < <(python3 -c 'import json, sys
m = json.load(open(sys.argv[1]))
ps = m.get("patches") or [m["toolchain"].removeprefix("leanprover/lean4:v")]
print("\n".join(ps))' "$release/metadata.json")
tag=${lean%.*}-999.0
from=leap-${revision:0:10}-$platform name=leap-$tag-$platform
mkdir -p "$site/release" "$site/download/$tag"
work=$(mktemp -d "$site/.work.XXXXXXXX")
tar -C "$work" -xzf "$release/$from.tar.gz"
mv "$work/$from" "$work/$name"
COPYFILE_DISABLE=1 tar -C "$work" -czf "$site/download/$tag/$name.tar.gz" "$name"
rm -rf "$work"
cp "$release/$from.debug" "$site/download/$tag/$name.debug"
(cd "$site/download/$tag" && sha256_sum "$name.tar.gz" "$name.debug" > SHA256SUMS)
: > "$site/release/tags.txt"
for patch in "${patches[@]}"; do
  echo "$tag $patch" >> "$site/release/tags.txt"
  echo "$tag $patch" >> "$here/../tags.txt"
done
echo "$tag"
