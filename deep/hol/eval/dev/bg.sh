#!/bin/bash
# usage: dev/bg.sh <name> <file>...   -- sync, start hol detached on hbox (PID file, log, done marker)
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
name=$1; shift
rsync -a --exclude .hol --exclude '*.uo' --exclude '*.ui' --exclude '*Theory.*' "$here/" hbox:lanes/liml-deep/work/deep/hol/eval/
ssh hbox ". ~/lanes/liml-deep/env.sh; cd ~/lanes/liml-deep/work/deep/hol/eval && rm -f dev/$name.done && (nohup setsid bash -c 'cat $* | SWARM_MEM_MAX=24G timeout 3000 swarm-build hol > dev/$name.log 2>&1; touch dev/$name.done' > /dev/null 2>&1 & echo \$! > dev/$name.pid)"
