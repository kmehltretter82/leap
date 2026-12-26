#!/usr/bin/env bash
# split-vm.sh PROJECT...: the prototype's times on a pool VM
set -uo pipefail; export SPLIT_ARGS=--no-olean FORK=1
top=$(cd "$(dirname "$0")/.." && pwd); D=$HOME/code/leap-scratch; export SPLIT_ROOT=$HOME/fork-split; mkdir -p $SPLIT_ROOT/bin-split $SPLIT_ROOT/split/home/.cache/leap/toolchains; cd $top
S=$D/deps/leap/$(python3 -B bench/leapmeta-key.py dir HEAD); ls -d $S || exit 1
cp leap/target/release/leap-{elab,launch} $SPLIT_ROOT/bin-split/; ln -sfn leap-elab $SPLIT_ROOT/bin-split/leap; (cd leap && LEAP_TOOLCHAIN=$S ./native.sh $SPLIT_ROOT/bin-split/leap-elab 2>&1 | tail -1); ln -sfn $S $SPLIT_ROOT/split/home/.cache/leap/toolchains/leanprover--lean4---v4.37.0
bench/cpu-id.sh; nproc; free -g | sed -n 2p
for p in "$@"; do w=$SPLIT_ROOT/split/$p; [ -d $w ] || { cp -a $D/projects/$p $w; chmod -R u+w $w; }; (cd $w; for i in 1 2; do /usr/bin/env time -f "$p built in %e s, exit %x" env HOME=$SPLIT_ROOT/split/home ELAN_HOME=$HOME/.elan PATH=$HOME/.elan/bin:/usr/bin:/bin LANG=C.UTF-8 LAKE_NO_CACHE=1 $SPLIT_ROOT/bin-split/leap build --offline --no-olean -j $(nproc) 2>&1 | tail -4 | cut -c1-400; done); done
for p in "$@"; do python3 -B bench/split-run.py 0-$(($(nproc)-1)) 1 0,2 60 $p:edit; tail -60 $SPLIT_ROOT/split/$p-edit.log | cut -c1-200; done
DEBUG=1 python3 -B bench/split-run.py 0-15 1 2 60 $1:edit; echo TRACE; grep '^2: \(wait\|helper\)' $SPLIT_ROOT/split/$1-edit.log | cut -c1-1500 | head -60; echo TRACE-END; rm -rf $SPLIT_ROOT
