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
and keeps the same changes for cooperative tasks as the 4.35 branch.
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

## Checks on GitHub

[The port workflow](.github/workflows/port.yml) runs at each push to this branch, on
GitHub's standard Linux x86-64 runner. It makes the Rust checks above, compares the generated
bindings, then builds Lean core and LeapMeta from source and compares each module with
stock Lean's. Its summary counts the modules that passed in each part. The `set` artifact
is the verified toolchain set with its `leap-elab`, and `logs` has a failed build's reports.
Last, it builds all of Mathlib from source with that Leap, at the revisions
[the Mathlib check](bench/check-mathlib.py) pins.

When all of that passed, the run adds two files to the release `VERSION-builds`, named after the
commit: `leap-*` with `leap-elab`, its native library, the toolchain set and the license texts,
and `mathlib-*` with all of Mathlib as that `leap-elab` compiled it. Another repository's checks
can use them on the same runner: unpack `mathlib-*` into `~/.cache/leap`, check Mathlib and its
dependencies out at the pinned revisions, and build with that `leap-elab`. A different build of
Leap does not accept these compiled modules.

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
