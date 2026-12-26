#!/usr/bin/env bash
# split-cases.sh: the regression project on a pool VM
trap 'rm -rf "$HOME/fork-split/split"' EXIT
cd "$(dirname "$0")/.."; export SPLIT_ROOT=$HOME/fork-split
sed '/^trap/d;/split-run.py/d;/^for p in/d' bench/split-vm.sh > /tmp/split-setup2.sh; sed -i "s#top=.*pwd);#top=$PWD;#" /tmp/split-setup2.sh; bash /tmp/split-setup2.sh
export KEEP_LOGS=1; LEAP_TEST_PROOF_DEBUG=1 LEAP=$SPLIT_ROOT/bin-split/leap-elab bench/leap-build/proof-children.sh; echo "exit $?"; echo split-cases-done
