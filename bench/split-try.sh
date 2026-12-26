#!/usr/bin/env bash
# split-try.sh PROJECT: what a middle edit's modules plan and fork
trap 'rm -rf "$HOME/fork-split/split"' EXIT
set -uo pipefail; export SPLIT_ARGS=--no-olean SPLIT_ROOT=$HOME/fork-split; cd "$(dirname "$0")/.."
(cd leap; cargo test --release --bin leap-elab proof_times 2>&1 | grep -E "^test |test result|^error|panicked" > /tmp/times-test.txt) &
sed '/^trap/d;/split-run.py/d' bench/split-vm.sh > /tmp/split-setup.sh; sed -i "s#top=.*pwd);#top=$PWD;#" /tmp/split-setup.sh; bash /tmp/split-setup.sh "$1"
wait; cat /tmp/times-test.txt; DEBUG=1 python3 -B bench/split-run.py 0-15 1 0,2 $1:edit > /tmp/try.txt; grep median /tmp/try.txt; grep -hE "^split" $SPLIT_ROOT/split/$1/.lake/leap/build/lanes/*.log | cut -c1-220 | sort | head -90; echo split-try-done
