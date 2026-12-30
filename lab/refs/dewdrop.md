# Dewdrop

## What it is

[Dewdrop](https://dewdrop.sh) ([jtenner/dewdrop](https://github.com/jtenner/dewdrop), MIT) is a self-hosted compiler for its own language, Dew, that also takes C99, Rust, Zig, K1 and Lean 4. It lowers source straight to SSA without building an AST, and has its own x86-64, aarch64, riscv64 and wasm backends and linker. Proofs go to its own solvers and a linear proof checker (`K_CORE`), and some Lean declarations to a small CIC kernel. Lean files use its own library of about 1,900 lines in place of Lean's.

This page describes release v0.8.0 (2026-12-29) and the source at commit [`60afd3db`](https://github.com/jtenner/dewdrop/tree/60afd3db8909f851a697a6556bcc1ed69cb47cb3) (2026-12-29), examined on 2026-12-30.

## Claims

From its README and `docs/`:

- Generated code about as fast as clang -O3, with median builds of 31 ms.
- The top 500 Rust and the top 500 Zig libraries compile and test cleanly.
- "Full native Lean 4 compatibility", with a CIC kernel, tactics, `MetaM`, Lake and `.olean` files.
- "100% self-verified": all 426 `.dew` files pass `--prove-strict` with no `assume`.
- On its 18-case proof benchmark, 84 times faster than Lean 4, at about 4 MiB of memory.

## Verified

We ran the release binary (`dewdrop-linux-x86_64.tar.gz`, sha256 `9a2e6dc6…c2e8f`) in a container without network, and read parts of the source. Times come from a busy shared machine, so only side-by-side comparisons mean much.

### Soundness

The Lean prover accepts false theorems. Each of these files passes `dew lean --prove-strict --check`:

```lean
theorem bad : ∀ n : Nat, n * n = 0 := by decide
```

```lean
theorem bad : (2:Nat) ^ 3 ^ 2 = 64 := by rfl
```

```lean
theorem bad (a : BitVec 64) : a <<< 64 = a := by bv_decide
```

`theorem bad : ∀ p q : Prop, p → q := by tauto` passes `dew prove --prove-strict`. Stock Lean proves the negation of all four.

- **Cause of the `∀` cases**, from the code and consistent with every test: variables introduced by `∀` are not counted as parameters, so the bounded sweep takes its zero-parameter path, evaluates the goal once with every variable set to zero, and reports it proved ([`proof_driver.dew`](https://github.com/jtenner/dewdrop/blob/60afd3db8909f851a697a6556bcc1ed69cb47cb3/self_host/40_driver/proof_driver.dew#L18871), [`proof_jit.dew`](https://github.com/jtenner/dewdrop/blob/60afd3db8909f851a697a6556bcc1ed69cb47cb3/self_host/30_backends/proof_jit.dew#L1207)). With an ordinary parameter added to the theorem, the same goal is rejected.
- **Limit:** we did not get a proof of `False`. Every attempt to use a false lemma in a later theorem was rejected.
- **`.dew` files:** none of about 190 false claims was accepted.

### Other claims

| Claim | Result |
| --- | --- |
| Compiler for Dew | Real. It compiles its own 560,000 lines in 13 s on two cores. |
| Speed of generated code | Holds in our sample. On 24 of its own benchmark cases, Dew took 0.82 times clang -O3's time for the idiomatic versions and 0.99 times for the optimized ones (geometric means, 12 cases each). Of six C programs of ours, one ran 1.5 times slower than with clang and the others close or faster. |
| Build speed | Five of the six C programs compiled in 24–50 ms, against 78–190 ms with clang, and the sixth in 421 ms against 100 ms. We did not check the 31 ms median. |
| Rust | Ordinary programs miscompile silently: a prime sieve prints 0 instead of 168, and printing a sorted `Vec` with `{:?}` prints an address, both with exit code 0. |
| Zig | Integer code works. `std.debug.print` printed nothing and `ArrayList` was rejected. We did not supply Zig's standard library. |
| Top 500 libraries | No evidence found: `scripts/check_rust.py` and `scripts/check_zig.py` run only fixtures from the repository. Of 14 popular crates run with `dew test --cargo`, 7 failed (one by timeout), 4 ran no tests and 3 passed. `smallvec` failed 56 of 60 tests. |
| Lean 4 | It accepts 10 of 20 simple theorems that stock Lean accepts, and fails all nine of leap's files in its benchmark. Its `.olean` is a 72-byte record without declarations. Its kernel holds at most 65,536 terms and 4,096 declarations. |
| Proof speed | About 6 ms per small file, against about 200 ms with stock Lean, which loads the real library. |

### Self-verification

The full strict run over the compiler passes, in 17 s, but it does not establish that the compiler is correct:

- **Weak contracts:** a function needs some stated property, however trivial. At least 727 of 4,340 `returns` contracts cannot be false, such as `ok || !ok`. In `zig_lower.dew` it is 139 of 170.
- **Planted bugs:** of nine semantic bugs we planted in the kernel, checker, optimizer and frontends, seven passed. One made the kernel's `Nat.add` return one too many. Built-in example tests caught the other two. A tenth change, which broke a stated contract, was caught as it should be.
- **Unchecked steps:** the proof checker accepts bounded sweeps and some solver results without rechecking them, marked as `K_EXT`, and strict mode allows them. The theorems in `language_soundness.dew` are mostly sweeps over 4 to 256 cases, as its header says.

### Development

The repository has 506 commits from 2026-11-29 to 2026-12-29, the largest adding 97,000 lines. Its `AGENTS.md` asks each pull request to name the AI model used.

## Relevance

Goal 1 (fast building and checking). Nothing here would make leap faster. Its speed on Lean files comes from not loading Lean's library.

- **Checking each optimizer pass** is worth a look. `--validate-passes` evaluates a function before and after each pass on sample inputs and compares the results (`scripts/check_pass_tv.py`, `self_host/20_midend/proof_eval.dew`). The same check could find miscompiles in leap's own native-code path, where stock Lean gives nothing to compare with. It would help correctness, not speed.
- **A direct machine-code backend** (`self_host/30_backends/native_bw_core.dew`) avoids LLVM and compiles quickly. leap uses `llc -O1` for build-time native code, so this pays only if that step is a large share of build time, which we have not measured. It would be a large project.
- **Parsing without an AST** does not carry over: Lean's macros and tactics need syntax trees.
- **Flat term arrays and the SAT path** offer nothing new. leap has term handles with hash-consed values, and runs CaDiCaL with native certificate handling. Dewdrop rejects 128-bit vectors.
- **Planting bugs** in leap's kernel, to confirm that its proofs catch them, is a test this comparison suggests.
