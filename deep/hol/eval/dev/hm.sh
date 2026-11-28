#!/bin/bash
# usage: dev/hm.sh <target>...   -- sync sources, run Holmake detached on hbox under swarm-build, wait, show tail
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
rsync -a --exclude .hol --exclude dev --exclude '*Theory.*' --exclude '*.uo' --exclude '*.ui' "$here/" hbox:lanes/liml-deep/work/deep/hol/eval/
ssh hbox "cd ~/lanes/liml-deep/work/deep/hol/eval && rm -f hm.done && (nohup setsid bash -c '. ~/lanes/liml-deep/env.sh; SWARM_MEM_MAX=24G swarm-build \$HOLDIR/bin/Holmake $* > hm.log 2>&1; touch hm.done' >/dev/null 2>&1 & echo \$! > hm.pid); until test -e hm.done; do sleep 5; done; tail -n 40 hm.log"
