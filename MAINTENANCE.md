# Lean 4.33 maintenance

This experimental branch starts from this fork's Lean 4.34.1 port at
`e5f8e91ded`. Its target is [Lean v4.33.1](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
with [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
Verify the exact revision and every dependency in Mathlib's manifest with
the check below. Merge shared fixes from the 4.34 branch while keeping
the target-specific pins, generated interfaces and cache identities separate.

The C header follows [Lean 4.33.1](https://github.com/leanprover/lean4/blob/v4.33.1/src/include/lean/lean.h)
with Leap's cooperative task handling. Leap links its own mimalloc and
retains the size check that sends large allocations to `mi_malloc`.
The version header keeps the x86-64 platform template that Leap replaces
with the actual target when it writes a project's headers.

Lean 4.33's command state ends at `snapshotTasks`. The command and
module linters share one task. `Meta.Config` has 19 fields and its key ends
at bit 22. When Leap requests matcher reduction, LeapMeta sets
`Meta.Context.canUnfold?` to `canUnfoldAtMatcher`. The parser context
accepts one optional forbidden token. Nested restrictions replace the
outer token, and identifiers remain valid. Parser caches use format 7
to keep them separate from tables with the newer combinator.

The binding generator uses the matching Lean 4.33.1 release. Its clauses
are lists of literal pairs. Its `constructor` tactic takes the first
applicable constructor. The artifact container and environment entries
use 4.33.1-specific encodings. Keep its caches and build sets separate
from 4.34.1. Repeat the fixture and runtime checks after any shared merge.

Leap runs the 4.33.1 toolchain IR for Grind's [subsingleton traversal](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean)
and for the compiler's [toDecl](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Compiler/LCNF/ToDecl.lean)
and [ToLCNF.toLCNF](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Compiler/LCNF/ToLCNF.lean)
passes. This preserves the 4.33 handling of recursive constants.
The 4.35 Rust implementations in `terms/mark.rs` and `lcnf_to_lcnf.rs`
remain outside the module tree.

## Checks

From the repository root, with the trusted matching release data under
`ELAN_HOME/toolchains` (default `~/.elan/toolchains`), run the Rust checks.
The build reads the version and revision from the header of `Init.olean` and
checks the revision against [the patch table](leap/lean-meta/lean-patches.tsv).
The IR test checks the core library call signatures and decodes function bodies
to check constructor layouts.

```sh
cargo check --locked --manifest-path leap/Cargo.toml --all-targets
python3 -B bench/gate/calls-check.py HEAD
cargo test --locked --manifest-path leap/Cargo.toml -p lean-rt --lib -- patches::tests::
cargo test --locked --manifest-path leap/Cargo.toml -p lean-rt --test toolchain_ir -- --include-ignored
cargo test --locked --manifest-path leap/Cargo.toml --bin leap-elab -- format_fixtures:: kernel_section_format dimacs_ core_context_434_preserves_fields_at_depth forbidden_token_433_is_scoped_and_only_applies_to_atoms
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
tar --zstd -xf leap-4.33-0.20-linux-x86_64.tar.zst
export PATH="$PWD/leap/bin:$PATH"
mkdir -p "$HOME/.cache/leap"
tar --zstd -xf mathlib-4.33-0.20-linux-x86_64.tar.zst -C "$HOME/.cache/leap"
leap --version
```

Mathlib's compiled cache still needs its [sources at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
and the eight dependencies from its manifest. Keep the project's Lean 4.33.1 pin.
The cache belongs to the Leap binary from the same archive pair.

## Checks on GitHub

Pushes to `lean-4.33` run independent Linux x86-64 and ARM64 builds, except for Markdown-only
changes. Each checks Rust and bindings, compares Lean core with stock, tests LeapMeta and the
smoke project, builds all of Mathlib and verifies the packaged Leap on a separate project.
The first passing platform creates **leap 4.33-0.20** at the tested commit. The other platform
adds its files when ready. Later commits with the same version keep publishing commit-named
archives to the existing `4.33.1-builds` prerelease. The numbered tag stays fixed.
Only numbered releases for Lean 4.33 get the **Latest** badge on this fork.

On the fork's default branch, choose **Actions → Leap 4.33 for Apple Silicon → Run workflow**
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
