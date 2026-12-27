#!/usr/bin/env bash
# release/aarch64/site.sh RELEASE SITE: the release build RELEASE (release/build.sh's output) as a release site at SITE,
# laid out as install.sh reads it (SITE/release/tags.txt, SITE/download/TAG/), so that the binary cache's scripts
# (release/cache-package.sh, release/cache-dependency.sh) install it before it is published, with the kits for native
# executables beside it and the tag in its metadata.json, as release/publish.py puts them. SITE/bin/curl, first on the PATH of
# what uses the site, stands for GitHub's page of the release, from which leap takes a kit. Prints the TAG it has there,
# X.Y-999.0, which no release has and those scripts take for one newer than all; the checkout's release/tags.txt lists it
# too, for them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
release=$(realpath "$1") site=$(realpath -m "$2")
(cd "$release" && sha256sum -c --quiet SHA256SUMS)
field() { python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$release/metadata.json" "$1"; }
revision=$(field revision) platform=$(field platform) lean=$(field toolchain | sed 's/^leanprover\/lean4:v//')
mapfile -t patches < <(python3 -c 'import json, sys
m = json.load(open(sys.argv[1]))
ps = m.get("patches") or [m["toolchain"].removeprefix("leanprover/lean4:v")]
print("\n".join(ps))' "$release/metadata.json")
tag=${lean%.*}-999.0
from=leap-${revision:0:10}-$platform name=leap-$tag-$platform
mkdir -p "$site/release" "$site/download/$tag"
work=$(mktemp -d -p "$site")
tar -C "$work" -xzf "$release/$from.tar.gz"
mv "$work/$from" "$work/$name"
python3 - "$work/$name/metadata.json" "$tag" <<'PY'
import json, sys
from pathlib import Path
metadata = Path(sys.argv[1])
metadata.write_text(json.dumps({"tag": sys.argv[2], **json.loads(metadata.read_text())}, indent=1) + "\n")
PY
tar -C "$work" -I 'gzip -1' -cf "$site/download/$tag/$name.tar.gz" "$name"
rm -rf "$work"
cp "$release/$from.debug" "$site/download/$tag/$name.debug"
(cd "$site/download/$tag" && sha256sum "$name.tar.gz" "$name.debug" > SHA256SUMS)
: > "$site/release/tags.txt"
for patch in "${patches[@]}"; do
  cp "$release/leap-kit-${revision:0:10}-$patch-$platform.tar.zst" "$site/download/$tag/leap-kit-$tag-$patch-$platform.tar.zst"
  echo "$tag $patch" >> "$site/release/tags.txt"
  echo "$tag $patch" >> "$here/../tags.txt"
done
mkdir "$site/bin"
cat > "$site/bin/curl" <<'CURL'
#!/usr/bin/env bash
page=https://github.com/zksecurity/leap/releases/download/ url=${!#}
[[ $url = "$page"* ]] || exec /usr/bin/curl "$@"
[ "${*: -3:1}" = --output ] && exec cp "$(dirname "$0")/../download/${url#"$page"}" "${*: -2:1}"
echo "curl: not a download of leap's kit: $*" >&2
exit 2
CURL
chmod +x "$site/bin/curl"
echo "$tag"
