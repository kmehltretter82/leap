#!/usr/bin/env bash
# Link wrapper for macOS builds: invokes the C linker and applies an ad-hoc hardened-runtime
# code signature (`-o runtime`, without `get-task-allow`) to linked Mach-O executables so
# source builds and `cargo test` binaries satisfy the kernel worker's isolation check without
# a manual `codesign` step.
set -euo pipefail
"${CC:-cc}" "$@"
out=
prev=
for arg in "$@"; do
  if [ "$prev" = "-o" ]; then
    out=$arg
    break
  fi
  prev=$arg
done
if [ -n "$out" ] && [ -f "$out" ]; then
  case "$out" in
    *.dylib | *.so | *.a | *.rlib | *.rmeta) ;;
    *)
      if [ -x "$out" ]; then
        if ! err=$(codesign -f -s - -o runtime "$out" 2>&1); then
          printf '%s\n' "$err" >&2
          exit 1
        fi
      fi
      ;;
  esac
fi
