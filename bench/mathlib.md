# Mathlib benchmarks

The figures in the main README, in full. leap 4.37-0.15 as released (8c6f2bf636), against stock Lean 4.37.0, with Mathlib at b19a33db3379. The machine is an AMD Ryzen 9 7950X3D (16 cores, 128 GB RAM; Linux 7.0.0), measured from 2026-12-25 to 27. The 8 cores are CPUs 8-15, which share 32 MB of L3 cache, as on most processors; the other 8 share 96 MB. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, 8 cores | 29m 49s | 13m 36s | 2.19× |
| New project importing Mathlib, cache download + build, 8 cores | 23.5s | 20.4s | 1.15× |
| New project importing Mathlib, cache download + build, 16 cores | 24.0s | 21.4s | 1.12× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, 8 cores | 2.80 GiB | 1.87 GiB | 1.50× |
| New project importing Mathlib, cache download + build, 8 cores | 0.55 GiB | 0.65 GiB | 0.85× |
| New project importing Mathlib, cache download + build, 16 cores | 0.56 GiB | 0.62 GiB | 0.90× |

The from-source figures are one build each, from empty build outputs and caches, with leap's cache pointed at an empty directory so that leap builds Mathlib too. Stock builds Mathlib as the workspace, leap as a project's dependency.

The cache rows build a new project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`. They are the median of three rounds that alternate the two tools, and include the download from each tool's public cache.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
