#!/bin/bash
# usage: dev/run.sh <tail-lines> <file>...   -- sync this directory to hbox and pipe the files into hol
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
n=$1; shift
rsync -a --exclude .hol --exclude '*.uo' --exclude '*.ui' --exclude '*Theory.*' "$here/" hbox:lanes/liml-deep/work/deep/hol/eval/
ssh hbox ". ~/lanes/liml-deep/env.sh; cd ~/lanes/liml-deep/work/deep/hol/eval && cat $* | SWARM_MEM_MAX=24G timeout 1500 swarm-build hol 2>&1 | tail -n $n"
