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
