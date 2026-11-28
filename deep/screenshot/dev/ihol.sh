#!/bin/bash
: "${LIML_BOX:?set LIML_BOX to the build host}"; : "${LIML_TREE:=lanes/liml-shot}"
# usage: dev/ihol.sh <dir under deep/screenshot/hol> <Script.sml> <line> <tactic file>
# Sync the directory, then on the build box load the script's ancestors and its first <line>-1 lines
# and run the tactic file in an interactive hol (foreground, memory-capped, TMO seconds, default 900).
set -euo pipefail
here=$(cd "$(dirname "$0")/../hol" && pwd)
d=$1; f=$2; n=$3; t=$4
rsync -a --exclude .hol --exclude '.ihol-*' "$here/$d/" $LIML_BOX:$LIML_TREE/work/deep/screenshot/hol/$d/
tn=.ihol-tac-$$.sml
scp -q "$t" $LIML_BOX:$LIML_TREE/work/deep/screenshot/hol/$d/$tn
ssh $LIML_BOX "TMO=${TMO:-900} TAIL=${TAIL:-80} ~/$LIML_TREE/ihol $d $f $n $tn; rm -f ~/$LIML_TREE/work/deep/screenshot/hol/$d/$tn"
