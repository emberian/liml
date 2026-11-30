#!/bin/sh
# Run the living display: nine vats (one process each, all running the one program `living`) and the
# terminal.  This script starts and stops processes (by PID file only), injects the outside world's
# configuration messages and copies files; what the vats do is decided by the CakeML program.
#
#   living.sh fresh DIR            a new system: the seven vats configured, started
#   living.sh start DIR            start the vats on DIR (after a restore, or after stop)
#   living.sh front DIR            the terminal on DIR (vats running: live; vats stopped: frozen)
#   living.sh cut DIR OUT          a capture while the vats run (also ctrl-\ in the front)
#   living.sh restore CAP DIR      a system directory holding exactly the capture CAP
#   living.sh stop DIR             stop the vats (PID files)
#   living.sh restart1 DIR ID [BINARY]   stop one vat (PID file) and start BINARY (default: living) on
#                                  the same journal and spool while the others keep running
# VAT_BIN_<id>=PATH runs another binary as vat <id> (it must speak the same messages).
#   living.sh pack CAP FILE.tar / unpack FILE.tar CAP     carry a capture to another machine
#
# BIN (default ./bin next to this script) holds `living`, `living_tool` and `board_tool` (build.sh).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
BIN=${BIN:-$here/bin}
VATS="1 2 3 4 5 6 7 8 9"
cmd=$1; shift
start1() {
  D=$1; id=$2
  b=$(eval echo "\${VAT_BIN_$id:-$BIN/living}")
  VAT_ID="$id" VAT_DIR="$D" nohup "$b" >> "$D/vat.$id.log" 2>&1 &
  echo $! > "$D/vat.$id.pid"
}
inj() { "$BIN/living_tool" inject "$@"; }
case "$cmd" in
  fresh)
    D=$1
    if [ -e "$D" ]; then echo "$D exists" >&2; exit 2; fi
    mkdir -p "$D/spool"
    # roles: 1 compositor; 2 clock; 3 counter (colour 88, id 3); 4 feed (feeds vat 3);
    # 5 text field; 6 switch (rewires surface 2 between vats 7 and 3); 7 counter (colour 24, id 7)
    # The residents take their roles first, so that the compositor's first messages to them (attach:
    # send your view) find them configured; then the compositor.
    inj "$D" 2 0 2
    inj "$D" 3 0 3 88 3
    inj "$D" 4 0 4 3
    inj "$D" 5 0 5
    inj "$D" 6 0 6 2 7 3
    inj "$D" 7 0 3 24 7
    inj "$D" 8 0 7 5 9
    inj "$D" 9 0 8 ${LIVING_LAX:-0}
    for id in 2 3 4 5 6 7 8 9; do start1 "$D" $id; done
    "$BIN/board_tool" settle "$D" > /dev/null
    inj "$D" 1 0 1
    start1 "$D" 1 ;;
  start)
    D=$1
    for id in $VATS; do
      if [ -f "$D/vat.$id.pid" ] && kill -0 "$(cat "$D/vat.$id.pid")" 2>/dev/null; then continue; fi
      start1 "$D" $id
    done ;;
  stop)
    D=$1
    for id in $VATS; do
      if [ -f "$D/vat.$id.pid" ]; then kill "$(cat "$D/vat.$id.pid")" 2>/dev/null || true; rm -f "$D/vat.$id.pid"; fi
    done ;;
  restart1)
    D=$1; id=$2
    if [ -f "$D/vat.$id.pid" ]; then kill "$(cat "$D/vat.$id.pid")" 2>/dev/null || true; rm -f "$D/vat.$id.pid"; fi
    if [ -n "${3:-}" ]; then eval "VAT_BIN_$id=\$3"; fi
    start1 "$D" "$id" ;;
  front) exec "$BIN/living_tool" front "$1" ;;
  cut) exec "$BIN/living_tool" cut "$1" "$2" ;;
  restore)
    CAP=$1; D=$2
    if [ -e "$D" ]; then echo "$D exists" >&2; exit 2; fi
    mkdir -p "$D/spool"
    cp "$CAP"/j.* "$D/"
    cp "$CAP"/spool/* "$D/spool/" ;;
  pack) tar -C "$1" -cf "$2" . ;;
  unpack) mkdir -p "$2"; tar -C "$2" -xf "$1" ;;
  *) echo "unknown command $cmd" >&2; exit 2 ;;
esac
