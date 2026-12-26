#!/usr/bin/env bash
cd "$(dirname "$0")/../leap"; cargo check --release --bin leap-elab 2>&1 | grep -E "^(error|warning: unused)|^ +--> |^ +\||Finished" | head -90; echo split-check-done
