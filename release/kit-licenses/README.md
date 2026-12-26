# Third-party software in this kit

The kit has the C compiler, linker, headers and libraries with which leap builds native executables. They are stock Lean's, byte for byte, from its toolchain of the same version, but for `bin/llvm-nm`, which is Rust's.

| What | Files | License | License text |
|---|---|---|---|
| Lean, CaDiCaL | `include/lean`, `lib/lean` | Apache-2.0; MIT | `../LICENSE`, `../LICENSES` |
| LLVM, Clang, LLD, libc++, libunwind | `bin`, `include/clang`, `lib/clang`, `lib/libLLVM*`, `lib/libclang-cpp*`, `lib/libc++*`, `lib/libunwind*` | Apache-2.0 with LLVM exceptions | `../LICENSES` |
| GNU MP 6.3.0 | `lib/libgmp.a` | LGPL-3.0-or-later (or GPL-2.0-or-later) | `../LICENSES` (LGPL 3), `GPL-3.0.txt` |
| The GNU C Library, 2.26 on x86-64 and 2.27 on aarch64 | `lib/glibc`, `lib/*crt*.o` | LGPL-2.1-or-later and others | `../LICENSES` |
| GCC's libgcc_s and libatomic, 7.3.0 on x86-64 and 7.4.0 on aarch64 | `lib/libgcc_s*`, `lib/libatomic*` | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `GPL-3.0.txt`, `GCC-RUNTIME-LIBRARY-EXCEPTION.txt` |
| OpenSSL | `lib/libssl.a`, `lib/libcrypto.a` | Apache-2.0 | `OpenSSL.txt` |
| libuv | `lib/libuv.a` | MIT and others | `libuv/` |
| zlib 1.2.11 | `lib/libz*` | Zlib | `zlib.txt` |

An executable built with the kit contains parts of some of these libraries, or loads them, and each keeps its own license there. For the runtime libraries of GCC, the GCC Runtime Library Exception says when code compiled with them can be under a license of one's choice. For GNU MP and the GNU C Library, see the LGPL's conditions on distributing a linked executable, including how recipients can use a modified library. The kit links GNU MP statically, and the GNU C Library as a shared library with its small startup and `nonshared` objects.

## Source code of the GNU libraries

leap changes none of them. Their source code can be downloaded, at no charge, from:

- GNU MP: <https://gmplib.org/download/gmp/gmp-6.3.0.tar.xz>
- The GNU C Library: <https://ftp.gnu.org/gnu/glibc/glibc-2.26.tar.xz> (x86-64), <https://ftp.gnu.org/gnu/glibc/glibc-2.27.tar.xz> (aarch64)
- GCC: <https://ftp.gnu.org/gnu/gcc/gcc-7.3.0/gcc-7.3.0.tar.xz> (x86-64), <https://ftp.gnu.org/gnu/gcc/gcc-7.4.0/gcc-7.4.0.tar.xz> (aarch64)

Lean's own release has built them from these, with patches, by recipes that its repository pins. In the tag of the kit's Lean version (`patch` in `../identity.json`, `X.Y.Z` here) these are:

- `https://github.com/leanprover/lean4/blob/vX.Y.Z/flake.nix`, with the versions and changes for each library, GNU MP's among them, and `https://github.com/leanprover/lean4/blob/vX.Y.Z/flake.lock`, with the exact Nixpkgs releases
- `https://github.com/leanprover/lean4/blob/vX.Y.Z/script/prepare-llvm-linux.sh`, which takes the libraries over into Lean's toolchain

The Nixpkgs releases have the patches and build instructions, or the addresses from which they fetch patches:

- For the GNU C Library, GCC and the build of GNU MP: Nixpkgs 18.03 on x86-64 (<https://releases.nixos.org/nixos/18.03/nixos-18.03.133402.cb0e20d6db9/nixexprs.tar.xz>) and 19.03 on aarch64 (<https://releases.nixos.org/nixos/19.03/nixos-19.03.173691.34c7eb7545d/nixexprs.tar.xz>)
- For GNU MP's source: Nixpkgs unstable of commit 88d3861acdd3 (<https://releases.nixos.org/nixos/unstable/nixos-26.05pre931542.88d3861acdd3/nixexprs.tar.xz>)
