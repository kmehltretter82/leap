# Lean 4.35 maintenance

This branch keeps Lean and Mathlib at **v4.35.0**. Its starting point is
[upstream's last 4.35 change](https://github.com/zksecurity/leap/commit/7ef48377e136ea28ce37573fcd66adc63f0d79b4).
The first merge brings in [the 4.36 line through Leap 0.20](https://github.com/zksecurity/leap/commit/c9aeede5ffbbd620d0ccdb1fea21786965770370),
including its Apple Silicon work. Use that line for subsequent shared fixes while it is maintained.
The upstream release catalog and the kernel verification project's own pins stay independent of the target.

Merge changes into this branch in one direction. Review changes to generated bindings, the
environment and IR object layouts, version-specific primitives, and the cache format before
accepting a merge. For example, Lean 4.35 has a single discrimination tree node constructor,
and IR declaration information is an optional name. A clean textual merge can still break both.

## Checks

From the repository root, with the trusted matching release data under
`ELAN_HOME/toolchains` (default `~/.elan/toolchains`), run the Rust checks.
The build reads the version and revision from the header of `Init.olean` and
checks the revision against [the patch table](leap/lean-meta/lean-patches.tsv).
The IR test checks the core library call signatures and decodes function bodies
to check constructor layouts.

```sh
cargo check --locked --manifest-path leap/Cargo.toml --all-targets
cargo test --locked --manifest-path leap/Cargo.toml -p lean-rt --test toolchain_ir -- --include-ignored
cargo test --locked --manifest-path leap/Cargo.toml --bin leap-elab -- format_fixtures:: kernel_section_format
cargo test --locked --manifest-path leap/Cargo.toml --lib -- the_format_digest_is_recorded toolchain_key_preserves_linux_values_and_separates_platforms
```

[The Mathlib check](bench/check-mathlib.py) checks the exact Git revisions, the two
toolchain files and all dependencies listed by Mathlib. Give it a clean, separate
checkout of Mathlib with those dependencies already present.

```sh
python3 bench/check-mathlib.py /path/to/mathlib
```

## Downloads

Use the Leap and Mathlib archives for the same platform from the same release.
This fork distributes manual installations. The upstream installer uses a different package format.
Check the two downloads against `SHA256SUMS`. For example, on Linux x86-64, in a fresh directory
containing the two archives and the checksum file, run

```sh
sha256sum --ignore-missing -c SHA256SUMS
tar --zstd -xf leap-4.35-0.20-linux-x86_64.tar.zst
export PATH="$PWD/leap/bin:$PATH"
mkdir -p "$HOME/.cache/leap"
tar --zstd -xf mathlib-4.35-0.20-linux-x86_64.tar.zst -C "$HOME/.cache/leap"
leap --version
```

Mathlib's compiled cache still needs its [sources at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
and the eight dependencies from its manifest. Keep the project's Lean 4.35.0 pin.
The cache belongs to the Leap binary from the same archive pair.

## Checks on GitHub

### Development

`dev/lean-4.35` integrates the changes from [upstream Lean 4.36 through #1911](https://github.com/zksecurity/leap/commit/878c072c6afea01693a44687295fdbe580ed1ee6).
It keeps the 4.35.0 source and Mathlib pins, runtime layout and generated bindings.
The new compiled names in the module format require a fresh set of artifacts.
The upstream kernel and its verification sources stay together at the 4.36 revision.
The CI tests exercise that kernel on the port. They do not prove the entire port correct.

Push code changes here to run **Leap development**. Each Linux runner checks the Rust
code, generated bindings, runtime signatures and artifact formats, rebuilds the core
libraries, runs the smoke and [proof regression tests](bench/port/Backport.lean),
and builds the pinned Mathlib. The regression script also checks that changing an
import invalidates a proof and restoring it makes the proof pass again. A separate
x86-64 job runs the kernel tests. A newer push supersedes an unfinished run.

Development builds use read-only repository permissions. Download the matching archives
and failure logs from the Actions run. They expire after 14 days. The development workflow
cannot publish to the numbered release or the rolling prerelease.

### Releases

Pushes to `lean-4.35` run independent Linux x86-64 and ARM64 builds, except for Markdown-only
changes. Each checks Rust and bindings, compares Lean core with stock, tests LeapMeta and the
smoke project, builds all of Mathlib and verifies the packaged Leap on a separate project.
The first passing platform creates **leap 4.35-0.20** at the tested commit. The other platform
adds its files when ready. Later commits with the same version keep publishing commit-named
archives to the existing `4.35.0-builds` prerelease. The numbered tag stays fixed.
Only numbered releases for Lean 4.33 get the **Latest** badge on this fork.

On the fork's default branch, choose **Actions → Leap 4.35 for Apple Silicon → Run workflow**
and use `main`. This builds the same release commit and adds its two downloads to the
numbered release. A separate scheduled workflow checks the latest manual run every six
hours for up to seven days. It only retries unassigned Mac jobs when GitHub reports a
runner shortage. A failed build, a manual cancellation or a newer request ends the retries
for that run. Re-run a failed publication job on its own to reuse the checked archives
within the 14-day artifact retention period.

## Bootstrapping the support code

A maintainer building Leap itself can use the matching Lake installation to
check the Lean support code and generate bindings before there is a working
Leap distribution. The following commands run in `leap/lean-meta`. They
build modules without linking executables. Check `LeapServer.lean` separately
because the package does not declare a target for it.

```sh
lake build +LeapMeta +LakeOptions +Views
lake env lean LeapServer.lean
rt=../lean-rt/src
lake env lean --run Views.lean "$rt/views.list" | cmp "$rt/views.rs" -
lake env lean --run Views.lean calls "$rt/views.list" "$rt/calls.list" | cmp "$rt/calls.rs" -
lake env lean --run Views.lean overrides "$rt/views.list" "$rt/overrides.list" | cmp "$rt/overrides.rs" -
```

## Running Leap

A working Leap needs a base dependency set containing Lean core and LeapMeta
for this target, platform and artifact format. A Rust build alone cannot create
that set. Point `LEAP_TOOLCHAIN` at a matching set if the release does not already
bundle one. A `no base dependency set` error occurs before project elaboration.
See [how Leap locates the set](leap/src/cli.rs#L15523) and
[the release packaging inputs](release/build.sh#L2-L6). The upstream
[seed process](bench/lanes/leap-seed.sh#L16) requires an existing core build and
[calls external compilers](bench/file-build/dependencies.py#L224-L244).

With Leap from the current commit on the path, check the support code and run
the complete Mathlib build. The second command checks the launcher's commit
and target first. Both commands leave dependency revisions unchanged.

```sh
(cd leap/lean-meta && leap build --offline --no-olean +LeapMeta +LakeOptions +Views && leap lean LeapMeta.lean && leap lean LeapServer.lean)
python3 bench/check-mathlib.py /path/to/mathlib --build
```

A successful Rust check alone leaves the Lean support code, the generated bindings
for LeapMeta, the native library, and the Mathlib build unverified. Keep this branch
unreleased until those checks pass.
