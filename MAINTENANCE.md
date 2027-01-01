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

## Checks on GitHub

[The port workflow](.github/workflows/port.yml) runs native Linux x86-64, Linux ARM64 and
Apple Silicon macOS jobs in parallel on a push to this branch, except for Markdown-only changes. Each platform
checks Rust and the generated bindings, compares Lean core and LeapMeta with the reference
build, runs the smoke project and builds all of [the pinned Mathlib](bench/check-mathlib.py).
Linux ARM64 also checks the native library's AArch64 calls. A newer push supersedes the earlier run on this branch.

| Platform | Toolchain artifact | Compiled Mathlib artifact |
| --- | --- | --- |
| Linux x86-64 | `set-Linux-X64` | `mathlib-Linux-X64` |
| Linux ARM64 | `set-Linux-ARM64` | `mathlib-Linux-ARM64` |
| macOS Apple Silicon | `set-macOS-ARM64` | `mathlib-macOS-ARM64` |

Each Linux architecture publishes its own Leap and Mathlib archives and checksums to
`4.33.1-builds` after its own checks pass. Files for Intel and AMD use `linux-x86_64`.
Files for 64-bit ARM Linux use `linux-aarch64`. Neither Linux job waits for the other
architecture or for macOS. The macOS jobs report their results in Actions and keep
their artifacts for 14 days.
Use the toolchain and Mathlib from the same commit and platform. Unpack the compiled
Mathlib archive into `~/.cache/leap` and check out the matching Mathlib and dependency
sources before building a project with that Leap.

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
