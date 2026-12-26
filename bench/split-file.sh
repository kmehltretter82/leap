#!/usr/bin/env bash
# split-file.sh: one file with leap lean
trap 'rm -rf "$HOME/fork-split/split"' EXIT
cd "$(dirname "$0")/.."; export SPLIT_ROOT=$HOME/fork-split FORK=1
sed '/^trap/d;/split-run.py/d;/^for p in/d' bench/split-vm.sh > /tmp/split-setup1.sh; sed -i "s#top=.*pwd);#top=$PWD;#" /tmp/split-setup1.sh; bash /tmp/split-setup1.sh
for f in bench/split-files/*.lean; do echo "FILE $f"; timeout 100 env HOME=$SPLIT_ROOT/split/home ELAN_HOME=$HOME/.elan PATH=$HOME/.elan/bin:/usr/bin:/bin $SPLIT_ROOT/bin-split/leap lean $f 2>&1 | grep -v "^$"; done; echo split-file-done
