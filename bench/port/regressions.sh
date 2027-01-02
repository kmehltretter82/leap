#!/usr/bin/env bash
# Run with this checkout's freshly built Leap and its matching toolchain set.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAP_NO_CACHE_FETCH=1
if [[ -n ${LEAP_TOOLCHAIN:-} ]]; then
    # Keep trial module artifacts out of the Mathlib archive assembled by CI.
    export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
    export HOME="$work/home"
    mkdir -p "$HOME"
fi
cp "$repo/leap/lean-meta/lean-toolchain" "$repo/bench/port/Backport.lean" "$work/"
cd "$work"
cat > lakefile.toml <<'TOML'
name = "PortRegression"
[[lean_lib]]
name = "Backport"
[[lean_lib]]
name = "Input"
[[lean_lib]]
name = "Consumer"
TOML
cp "$repo/leap/tests/fixtures/growing_goal_reaches_the_limit.lean" Heartbeat.lean
leap lean Heartbeat.lean
cat > Consumer.lean <<'LEAN'
import Backport
import Input

open Lean in
run_meta do
  let some (.thmInfo _) := (← getEnv).find? ``Backport.predOrZero.eq_2
    | throwError "expected a generated theorem after import"

example (n : Nat) : Backport.predOrZero (n + 1) = n := Backport.predOrZero_succ n

example : Backport.step 3 = 0 := rfl
example : marker = 41 := rfl
LEAN
printf 'def marker : Nat := 41\n' > Input.lean
leap build --offline --no-olean +Backport +Input +Consumer
leap lean Consumer.lean

# A stale dependency would let the old proof through. Require the proof
# diagnostic so an unrelated failure cannot satisfy the negative test.
printf 'def marker : Nat := 42\n' > Input.lean
if leap build --offline --no-olean +Consumer > changed.log 2>&1; then
    echo 'Consumer still passed after the imported value changed' >&2
    exit 1
fi
cat changed.log
grep -Fq 'Consumer.lean:' changed.log
grep -Fq 'marker = 41' changed.log
grep -Eiq 'rfl|reflexiv|definitionally equal|type mismatch' changed.log
printf 'def marker : Nat := 41\n' > Input.lean
leap build --offline --no-olean +Consumer
leap lean Consumer.lean
