# Sourced by bench scripts: the Lean version leap targets, from its one source, leap/lean-meta/lean-toolchain, as
# LEAN_TOOLCHAIN, LEAN_VERSION and LEAN_ELAN (elan's directory name of the toolchain).
LEAN_TOOLCHAIN=$(cat "$(dirname "${BASH_SOURCE[0]}")/../leap/lean-meta/lean-toolchain")
if [[ $LEAN_TOOLCHAIN == leanprover/lean4:v* ]]; then
  LEAN_VERSION=${LEAN_TOOLCHAIN#leanprover/lean4:v}
  LEAN_ELAN=leanprover--lean4---v$LEAN_VERSION
else
  LEAN_VERSION=${LEAN_TOOLCHAIN#*:}
  LEAN_ELAN=${LEAN_TOOLCHAIN//\//--}
  LEAN_ELAN=${LEAN_ELAN//:/---}
fi
