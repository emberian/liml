#!/bin/bash
# usage: dev/ihol.sh <dir under deep/hol> <Script.sml> <line> <tactic file>
# Sync the directory, then on the build box load the script's ancestors and its first <line>-1 lines
# and run the tactic file in an interactive hol (foreground, memory-capped, TMO seconds, default 900).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
d=$1; f=$2; n=$3; t=$4
rsync -a --exclude .hol --exclude '.ihol-input.sml' "$here/$d/" hbox:lanes/liml-deep2/work/deep/hol/$d/
scp -q "$t" hbox:lanes/liml-deep2/work/deep/hol/$d/.ihol-tac.sml
ssh hbox "TMO=${TMO:-900} TAIL=${TAIL:-80} ~/lanes/liml-deep2/ihol $d $f $n .ihol-tac.sml"
