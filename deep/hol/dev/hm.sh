#!/bin/bash
: "${LIML_BOX:?set LIML_BOX to the build host}"; : "${LIML_TREE:=lanes/liml-deep2}"
# usage: dev/hm.sh <dir under deep/hol> [Holmake args]
# Sync that directory to the build box and run Holmake there, detached, under a memory cap
# (PID file ~/$LIML_TREE/run/<dir>.pid, log ~/$LIML_TREE/logs/hm-<dir>.log).
# Waits up to WAITN*5 seconds (default 550) and prints the tail; rerun `dev/hmtail.sh <dir>` to look again.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
d=$1; shift
rsync -a --exclude .hol --exclude '.ihol-input.sml' "$here/$d/" $LIML_BOX:$LIML_TREE/work/deep/hol/$d/
ssh $LIML_BOX "WAITN=${WAITN:-110} TAIL=${TAIL:-40} ~/$LIML_TREE/hmw $d $*"
