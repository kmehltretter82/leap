"""Publish the tested port. Run on Ubuntu, with no executable from the build in PATH."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

TAG = "4.35-0.20"
PLATFORMS = {"ubuntu-24.04": "linux-x86_64", "ubuntu-24.04-arm": "linux-aarch64",
             "macos-15": "darwin-aarch64"}
NOTES = """Unofficial backport of Leap 0.20 for Lean 4.35.0. Each platform includes the matching Mathlib build.

For manual setup, extract the Leap archive and put its `leap/bin` on PATH. Extract the matching Mathlib archive into `~/.cache/leap`. See [the setup notes](https://github.com/kmehltretter82/leap/blob/4.35-0.20/MAINTENANCE.md#downloads) for the pinned sources."""


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def tag_commit():
    refs = json.loads(gh("api", f"repos/{{owner}}/{{repo}}/git/matching-refs/tags/{TAG}"))
    if any(r["ref"] == f"refs/tags/{TAG}" for r in refs):
        return gh("api", f"repos/{{owner}}/{{repo}}/commits/{TAG}", "--jq", ".sha").strip()
    return None


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def publish(revision, runner, folder):
    platform = PLATFORMS[runner]
    target = tag_commit()
    if runner == "macos-15" and target != revision:
        raise SystemExit("Mac downloads need the same commit as the existing Linux release")
    # Keep publishing branch builds under their commit names after a release is cut.
    rolling = target is not None and target != revision
    tag = "4.35.0-builds" if rolling else TAG
    prefix = f"4.35.0-{revision[:10]}" if rolling else tag
    suffix = f"{prefix}-{platform}"
    sums = folder / (f"SHA256SUMS-{suffix}" if rolling else "SHA256SUMS")
    files = []
    for kind in ("leap", "mathlib"):
        src = folder / f"{kind}.tar.zst"
        if src.is_symlink() or not src.is_file() or not 0 < src.stat().st_size < 2**31:
            raise SystemExit(f"Invalid release asset: {src}")
        files.append(src.rename(folder / f"{kind}-{suffix}.tar.zst"))
    hashes = {p.name: digest(p) for p in files}
    existing = {}
    if target is not None:
        release = json.loads(gh("api", f"repos/{{owner}}/{{repo}}/releases/tags/{tag}"))
        if release["draft"] or release["prerelease"] != rolling or release["immutable"]:
            raise SystemExit("Expected a writable release of the correct kind")
        for a in release["assets"]:
            name = a["name"]
            if a["state"] != "uploaded":
                raise SystemExit(f"Incomplete asset: {name}")
            existing[name] = a["digest"]
            if name in hashes and a["digest"] != "sha256:" + hashes[name]:
                raise SystemExit(f"Refusing to overwrite {name}")
            if not rolling and name.endswith(".tar.zst"):
                if not re.fullmatch(r"[a-z0-9._-]+", name) or not re.fullmatch(r"sha256:[0-9a-f]{64}", a["digest"] or ""):
                    raise SystemExit(f"Invalid existing asset: {name}")
                hashes[name] = a["digest"][7:]
    sums.write_text("".join(f"{h}  {n}\n" for n, h in sorted(hashes.items())))
    if target is None:
        gh("release", "create", tag, "--target", revision, "--title", f"leap {tag}",
           "--notes", NOTES, "--latest=false", *map(str, files), str(sums))
    else:
        missing = [str(p) for p in files if p.name not in existing]
        if missing:
            gh("release", "upload", tag, *missing)
        if existing.get(sums.name) != "sha256:" + digest(sums):
            gh("release", "upload", tag, "--clobber", str(sums))
    if not rolling and tag_commit() != revision:
        raise SystemExit("Release tag differs from the checked commit")
    assets = json.loads(gh("api", f"repos/{{owner}}/{{repo}}/releases/tags/{tag}"))["assets"]
    uploaded = {a["name"]: a["digest"] for a in assets if a["state"] == "uploaded"}
    for name, value in {**hashes, sums.name: digest(sums)}.items():
        if uploaded.get(name) != "sha256:" + value:
            raise SystemExit(f"GitHub digest mismatch for {name}")
    print(f"Verified {suffix} on {tag}")


if __name__ == "__main__":
    sha = os.environ["REVISION"]
    if not re.fullmatch("[0-9a-f]{40}", sha) or subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True).strip() != sha:
        raise SystemExit("Wrong source checkout")
    publish(sha, os.environ["BUILD_RUNNER"], Path(os.environ["RUNNER_TEMP"]) / "out")
