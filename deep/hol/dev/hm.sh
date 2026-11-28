#!/bin/bash
# usage: dev/hm.sh <dir under deep/hol> [Holmake args]
# Sync that directory to the build box and run Holmake there, detached, under a memory cap
# (PID file ~/lanes/liml-deep2/run/<dir>.pid, log ~/lanes/liml-deep2/logs/hm-<dir>.log).
# Waits up to WAITN*5 seconds (default 550) and prints the tail; rerun `dev/hmtail.sh <dir>` to look again.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
d=$1; shift
rsync -a --exclude .hol --exclude '.ihol-input.sml' "$here/$d/" hbox:lanes/liml-deep2/work/deep/hol/$d/
ssh hbox "WAITN=${WAITN:-110} TAIL=${TAIL:-40} ~/lanes/liml-deep2/hmw $d $*"
