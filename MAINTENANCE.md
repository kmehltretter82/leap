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
The IR test reads the declarations in the core libraries.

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

## Running Leap

A working Leap needs a base dependency set containing Lean core and LeapMeta
for this target, platform and artifact format. A Rust build alone cannot create
that set. Point `LEAP_TOOLCHAIN` at a matching set if the release does not already
bundle one. A `no base dependency set` error occurs before project elaboration.

With Leap from the current commit on the path, check the support code and run
the complete Mathlib build. The second command checks the launcher's commit
and target first. Both commands leave dependency revisions unchanged.

```sh
(cd leap/lean-meta && leap build --offline --no-olean +LeapMeta +LakeOptions +Views +LeapServer && leap lean LeapMeta.lean)
python3 bench/check-mathlib.py /path/to/mathlib --build
```

A successful Rust check alone leaves the Lean support code, the generated bindings
for LeapMeta, the native library, and the Mathlib build unverified. Keep this branch
unreleased until those checks pass.
