#!/bin/bash
: "${LIML_BOX:?set LIML_BOX to the build host}"; : "${LIML_TREE:=lanes/liml-shot}"
# usage: dev/hm.sh <dir under deep/screenshot/hol> [Holmake args]
# Sync that directory to the build box ($LIML_BOX:$LIML_TREE) and run Holmake there, detached, under a
# memory cap (PID file ~/$LIML_TREE/run/<dir>.pid, log ~/$LIML_TREE/logs/hm-<dir>.log).
# Waits up to WAITN*5 seconds and prints the tail; `dev/hmtail.sh <dir>` looks again.
set -euo pipefail
here=$(cd "$(dirname "$0")/../hol" && pwd)
d=$1; shift
rsync -a --exclude .hol --exclude '.ihol-*' "$here/$d/" $LIML_BOX:$LIML_TREE/work/deep/screenshot/hol/$d/
ssh $LIML_BOX "WAITN=${WAITN:-110} TAIL=${TAIL:-40} ~/$LIML_TREE/hmw $d $*"
