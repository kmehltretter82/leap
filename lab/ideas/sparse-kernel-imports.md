# Sparse kernel imports

The kernel checks a module over an environment that holds every declaration of its import closure. This note is about keeping that environment, while the kernel loads only what a check reads, so that a build needs no kernel image of its dependencies.

## What an image costs

leap replays the kernel sections of a dependency set once and keeps the result as an image, which every kernel process maps. For Mathlib with its dependencies, about 9,000 modules and 840,000 declarations:

| | |
| --- | ---: |
| Making the image by replay, once per dependency set | 13–20 s |
| The image on disk | 1.5 GB |
| Its packed form in the leap cache | 190 MB |
| Unpacking it after the download, half of it waiting for the disk | 5.4 s |

The kernel sections that it replays are 144 MB in the leap cache.

## What a check reads

Counted over a sample of Mathlib's modules, with everything that a module's declarations use transitively, but not the proofs of the theorems they use:

| Needed by a module | 10% | Median | 90% | Most |
| --- | ---: | ---: | ---: | ---: |
| Declarations (149 modules sampled) | 563 | 1,739 | 5,655 | 8,742 |
| Modules that declare these, outside Lean core | 4 | 80 | 264 | 487 |
| Modules with their import closures (1,002 sampled) | 246 | 1,199 | 2,549 | 3,573 |

Leaving out whole modules therefore helps only a file that imports much more than it uses, such as one with `import Mathlib`. Mathlib's own modules import little that they do not need.

## Why the unused declarations cannot be left out

A kernel that takes only the declarations a host names, and refuses one whose references are missing, does not keep the guarantee:

- **Axioms.** A producer checks `axiom h : ∀ P : Prop, P` and then `theorem t : ∀ P : Prop, P := h`. The section holds the type of `t` and a fingerprint of the theorem, and no reference to `h`. Taking `t` alone gives a closed proof of `∀ P : Prop, P` with no axiom in sight.
- **Clashes.** Two imports can declare the same name differently. With both, the kernel refuses them, also when the checked file never mentions the name. With one left out, it accepts.

## The form that keeps it

The imports stay complete, and only their storage is sparse:

- The whole ordered import graph is installed, one logical installation per module, each bound to the hash of its section and with its producer's history of proofs and axioms.
- The complete directory of every section in the closure is read. Modules, rows, block addresses and copies keep the identities they have in a full replay.
- The kernel decides freshness, visibility, competing copies and masks over the full view, and loads the payloads that it needs for that.
- The host's list of declarations is an untrusted hint of what to load first. An unloaded declaration is told apart from an absent one, also in a lookup that finds nothing. Missing data ends the check as an internal error, with no verdict, no message about the user's code and nothing published.

What to measure first is the floor of this form: hashing all sections of the closure and reading their complete directories, for one file and for a whole project build, in wall time and peak memory.

## What it would bring

- A new dependency set needs no replay and no image: the 13–20 s and the 1.5 GB above.
- The first use of Mathlib from an empty cache gains little, as the sections have to be there instead of the image: about 5 of 32 s, estimated from the sizes above and a traced run.

It is a verification project of its own. The row, provenance and reference invariants of the kernel's proof are stated for whole sections, so the sparse representation needs its own simulation of the reader, the views, commit and rollback, and image reuse. The interface needs Gregor's agreement before its proof starts.
