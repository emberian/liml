#!/bin/sh
# Run the upgrade scenario's vats in one system directory.  This script starts and stops processes (by
# PID file only), writes the outside world's messages into the spool, and prints what the counter shows;
# it decides nothing about what the vats do.  The vats are CakeML binaries on board_ffi.c.
#   live.sh CMD RUN [ARGS]      RUN is a name; the system directory is <here>/runs/RUN
#   live.sh fresh R; live.sh play R     to use it by hand
# Vats: 3 the counter, 7 the keeper.  Without the living display's compositor, this script writes the
# compositor's messages to the counter (vat 1: attach, press) itself.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
bin=${UPGRADE_BIN:-$here/bin}
cmd=$1; run=$2; shift 2
D=$here/runs/$run
t() { "$bin/board_tool" "$@"; }

# a 61-byte message from sender S (1 or 255) into the spool, atomically, at S's next free index
send() {
  s=$1; shift
  tmp=$D/spool/.tmp.$s.$$
  : > "$tmp"
  n=0
  for b in "$@"; do printf "\\$(printf %03o "$b")" >> "$tmp"; n=$((n + 1)); done
  head -c $((61 - n)) /dev/zero >> "$tmp"
  i=0
  until ln "$tmp" "$D/spool/$s.$i" 2>/dev/null; do i=$((i + 1)); done
  rm -f "$tmp"
}

# start vat ID running binary BIN, detached, with a PID file
start1() {
  id=$1; b=$2
  VAT_ID="$id" VAT_DIR="$D" nohup "$bin/$b" >> "$D/vat.$id.log" 2>&1 &
  echo $! > "$D/vat.$id.pid"
  echo "$b" > "$D/vat.$id.bin"
}

stop1() {
  id=$1
  if [ -f "$D/vat.$id.pid" ]; then kill -9 "$(cat "$D/vat.$id.pid")" 2>/dev/null || true; rm -f "$D/vat.$id.pid"; fi
}

# the counter's surface: the glyphs of its last update to the compositor
show() {
  last=$(ls "$D/spool" | grep '^3\.' | sort -t. -k2 -n | while read f; do
           if [ "$(od -An -tu1 -N3 "$D/spool/$f" | awk 'NR == 1 {print $1, $3}')" = "1 2" ]; then echo "$f"; fi
         done | tail -1)
  if [ -z "$last" ]; then echo "counter: (nothing shown yet)"; return; fi
  od -An -tu1 -v "$D/spool/$last" | tr -s ' ' '\n' | sed '/^$/d' | awk '
    NR == 10 { n = $1 } NR > 12 && NR <= 10 + n - 1 { if ($1 >= 32 && $1 < 127) printf "%c", $1 }
    END { printf "\n" }' | sed 's/^/counter shows:/'
  printf '  (counter runs %s, keeper runs %s)\n' "$(cat "$D/vat.3.bin" 2>/dev/null)" "$(cat "$D/vat.7.bin" 2>/dev/null)"
}

case "$cmd" in
  fresh)   # an empty system with the old counter and the old keeper running, and the counter attached
    case "$run" in ""|*/*|.*) echo "bad run name" >&2; exit 2 ;; esac
    rm -rf "$D"; mkdir -p "$D/spool"
    start1 3 counter1; start1 7 keeper1
    send 1 3 0 5 2 1 0; t settle "$D" 1 ;;
  add)     send 1 3 0 1 2 1 0 1 0 0; t settle "$D" 1 ;;          # a press on [ +1 ]
  reset)   send 1 3 0 1 2 1 0 10 0 0; t settle "$D" 1 ;;         # a press on [ reset ]
  upgrade) # replace vat ID's binary with BIN while everything else runs, then send it the upgrade record
    id=$1; b=$2
    stop1 "$id"; start1 "$id" "$b"; send 255 "$id" 0 20; t settle "$D" 1 ;;
  early)   # tooth: the upgrade record reaches vat ID while it still runs its old binary
    send 255 "$1" 0 20; t settle "$D" 1 ;;
  swap)    # replace vat ID's binary with BIN, sending nothing
    stop1 "$1"; start1 "$1" "$2"; sleep 1 ;;
  kill)    stop1 "$1" ;;
  start1)  start1 "$1" "$2" ;;
  show)    show ;;
  play)    # by hand, one key at a time: + and r press the buttons; k and c replace the keeper's or the
           # counter's code (L: the counter's lax twin); x kills the counter and starts it again on its
           # journal; q stops the vats.  Start from `fresh RUN`.
    show
    while printf 'key (+ r k c L x q)> ' && read -r k; do
      case "$k" in
        +) "$0" add "$run" ;;
        r) "$0" reset "$run" ;;
        k) "$0" upgrade "$run" 7 keeperU ;;
        c) "$0" upgrade "$run" 3 counterU ;;
        L) "$0" upgrade "$run" 3 counterL ;;
        x) b=$(cat "$D/vat.3.bin"); stop1 3; start1 3 "$b"; t settle "$D" 1 ;;
        q) stop1 3; stop1 7; exit 0 ;;
        *) continue ;;
      esac
      show
    done ;;
  wait)    t settle "$D" 1 ;;
  halt)    stop1 3; stop1 7 ;;
  logs)    cat "$D"/vat.*.log 2>/dev/null || true ;;
  *) echo "unknown command $cmd" >&2; exit 2 ;;
esac
