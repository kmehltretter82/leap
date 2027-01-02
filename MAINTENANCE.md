# Lean 4.34 maintenance

This experimental branch starts from this fork's 4.35 merge `013887e4f4`
and targets [Lean 4.34.1](https://lean-lang.org/doc/reference/latest/releases/v4.34.1/)
with Mathlib v4.34.1. The patch release includes runtime fixes. Merge shared fixes
from the 4.35 line, reviewing the target version, generated bindings, native runtime and
cache format each time. The upstream release catalog and the kernel verification
project's own pins stay independent of the target.

The branch changes the LeapMeta and benchmark fixture pins. In
[Core.Context](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/CoreM.lean#L201-L230),
the fields are stored directly in a single object. In
[Command.State](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Elab/Command.lean#L24-L36),
the final field is `prevLinterStates`. The [metavariable context](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/MetavarContext.lean#L351-L373)
has ten fields, ending in `dAssignment`. The C header starts with [Lean 4.34.1's header](https://github.com/leanprover/lean4/blob/v4.34.1/src/include/lean/lean.h)
and keeps the same changes for cooperative tasks as the 4.35 branch. It declares
`lean_st_ref_take` as used by the 4.34.1 runtime and `Init.System.ST`. The shipped header
still calls it `lean_st_ref_reset`.
No support for 4.34.0 is implied.

Leap executes the matching toolchain IR for Grind's `markNestedSubsingletons`
and the compiler's `toDecl` and `ToLCNF.toLCNF`. The 4.35 Rust implementations
in `terms/mark.rs` and `lcnf_to_lcnf.rs` remain outside the module tree.
The [4.34 visitor](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean)
classifies nested proofs inline. [The 4.34 compiler](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Compiler/LCNF/ToDecl.lean)
replaces constants before converting the declaration body to LCNF.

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
cargo test --locked --manifest-path leap/Cargo.toml --bin leap-elab -- format_fixtures:: kernel_section_format core_context_434_preserves_fields_at_depth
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
tar --zstd -xf leap-4.34-0.20-linux-x86_64.tar.zst
export PATH="$PWD/leap/bin:$PATH"
mkdir -p "$HOME/.cache/leap"
tar --zstd -xf mathlib-4.34-0.20-linux-x86_64.tar.zst -C "$HOME/.cache/leap"
leap --version
```

Mathlib's compiled cache still needs its [sources at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
and the eight dependencies from its manifest. Keep the project's Lean 4.34.1 pin.
The cache belongs to the Leap binary from the same archive pair.

## Checks on GitHub

### Development

`dev/lean-4.34` merges the 4.35 development branch with changes from [upstream Lean 4.36 through #1911](https://github.com/zksecurity/leap/commit/878c072c6afea01693a44687295fdbe580ed1ee6).
It keeps the 4.34.1 source and Mathlib pins, runtime layout and generated bindings.
The new compiled names in the module format require a fresh set of artifacts.
The kernel keeps the 4.34 port's equations for inductive Decidable. The upstream
refinement proof does not cover these equations. CI exercises them with regression tests.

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

Pushes to `lean-4.34` run independent Linux x86-64 and ARM64 builds, except for Markdown-only
changes. Each checks Rust and bindings, compares Lean core with stock, tests LeapMeta and the
smoke project, builds all of Mathlib and verifies the packaged Leap on a separate project.
The first passing platform creates **leap 4.34-0.20** at the tested commit. The other platform
adds its files when ready. Later commits with the same version keep publishing commit-named
archives to the existing `4.34.1-builds` prerelease. The numbered tag stays fixed.
Only numbered releases for Lean 4.33 get the **Latest** badge on this fork.

On the fork's default branch, choose **Actions → Leap 4.34 for Apple Silicon → Run workflow**
and use `main`. This builds the same release commit and adds its two downloads to the
numbered release. A separate scheduled workflow checks the latest manual run every six
hours for up to seven days. It only retries unassigned Mac jobs when GitHub reports a
runner shortage. A failed build, a manual cancellation or a newer request ends the retries
for that run. Re-run a failed publication job on its own to reuse the checked archives
within the 14-day artifact retention period.

## Bootstrapping the support code

The [seed build](bench/lanes/leap-seed.sh) first creates a temporary LeapMeta runtime
over the rebuilt core. The bootstrap images can assign different names to private
specializations, so [this first pass](bench/lanes/bootstrap-leapmeta.py) generates
them locally. The second pass runs with the regular specialization cache and
compares both modules against the reference build. Only that checked set goes
into the release.

After a change to the binding lists, build the matching support modules first.
`LeapMeta` imports `LeapMeta.CompilerWorklists` and Lean's own modules. The
generator `Views.lean` imports Lean and loads `LeapMeta` at run time. Both
can build before any Rust bindings are generated. Regenerate all three Rust
files from the same toolchain and review any differences before running the
Rust checks. The comparisons below verify the resulting files.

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
