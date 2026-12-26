#!/usr/bin/env bash
# split-equal.sh PROJECT: set up as split-vm.sh, then split-equal.py
trap 'rm -rf "$HOME/fork-split/split"' EXIT
set -uo pipefail; export SPLIT_ARGS=--no-olean FORK=1 SPLIT_ROOT=$HOME/fork-split; cd "$(dirname "$0")/.."
sed '/^trap/d;/split-run.py/d' bench/split-vm.sh > /tmp/split-setup.sh; sed -i "s#top=.*pwd);#top=$PWD;#" /tmp/split-setup.sh; bash /tmp/split-setup.sh "$1"
python3 -B bench/split-prof.py $1 Strata.Languages.Core.Counterexample.ValuationToRunSupport
