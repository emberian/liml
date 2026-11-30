#!/bin/bash
# The living display with the counter (vat 3) running in CakeML's REPL, its code changed by sending it
# source while a user process keeps clicking, captured while it runs, and restored.
#   demo.sh CAKE_DIR [WORKDIR]        on an x86-64 Linux machine; CAKE_DIR holds the CakeML release
#   restore half, on another x86-64 Linux machine:   demo.sh CAKE_DIR WORKDIR restore CAP.tar
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
living=$here/..
CAKE=${1:?CakeML release directory}
W=${2:-$(mktemp -d "${TMPDIR:-/tmp}/eval-demo.XXXXXX")}
mkdir -p "$W"
BIN=$W/bin; export BIN
"$living/build.sh" "$BIN" > /dev/null
"$here/build.sh" "$CAKE" "$W/evat" > /dev/null
cp "$here/sendcode.sh" "$W/evat/"
export VAT_BIN_3=$W/evat/evat BOARD_TOOL=$BIN/board_tool
L="$living/living.sh"
T="$BIN/living_tool"
screen() { "$T" screen "$1" > "$1.scr"; python3 "$living/../display/screen.py" "$1.scr"; }
pad() { screen "$1" | sed -n '7p'; }
bytes() { od -An -tu1 | tr -s ' \n' ' '; }
press() { # press and release at column $2, row $3 (from 0)
  set -- "$1" $(printf '\033[<0;%d;%dM\033[<0;%d;%dm' $(($2+1)) $(($3+1)) $(($2+1)) $(($3+1)) | bytes)
  local d=$1; shift; "$T" inject "$d" 1 1 $# "$@"; }
settle() { "$BIN/board_tool" settle "$1" > /dev/null; }

if [ "${3:-}" = restore ]; then
  R=$W/live
  "$L" unpack "$4" "$W/cap"
  "$L" restore "$W/cap" "$R"
  "$L" start "$R"
  settle "$R"
  echo "-- restored on $(uname -n) $(uname -m), no input yet:"; pad "$R"
  echo "-- what the counter's REPL compiled while re-reading its journal here:"
  grep -a 'Counter2\.' "$R/vat.3.log" | head -3
  press "$R" 20 6; press "$R" 20 6; settle "$R"
  echo "-- two presses on the pad:"; pad "$R"
  press "$R" 3 6; settle "$R"
  echo "-- a press on [0]:"; pad "$R"
  "$L" stop "$R"
  exit 0
fi

A=$W/a
echo "== 1. the living display; vat 3 is CakeML's REPL running vat_boot.cml; two presses on the pad"
"$L" fresh "$A"
settle "$A"; press "$A" 20 6; settle "$A"; press "$A" 20 6; settle "$A"
pad "$A"

echo "== 2. a user process keeps clicking; meanwhile new source for vat 3 is sent as messages"
( for i in $(seq 1 30); do press "$A" 20 6; sleep 0.1; done ) &
echo $! > "$W/clicker.pid"
sleep 0.5
"$W/evat/sendcode.sh" "$A" 3 "$here/twos.cml"
sleep 1
echo "-- the capture, taken while the clicks go on (the front's ctrl-\\ runs the same tool):"
"$T" cut "$A" "$W/cap" | tail -1
wait "$(cat "$W/clicker.pid")" 2>/dev/null || true; rm -f "$W/clicker.pid"
settle "$A"
echo "-- the REPL's own words on compiling it (vat 3's standard output):"
grep -a 'Counter2\.' "$A/vat.3.log" | head -3
echo "-- after the clicker's 30 presses: counted by ones before the source arrived, by twos after"
pad "$A"
press "$A" 3 6; settle "$A"
echo "-- a press on the new button [0]:"; pad "$A"
"$L" stop "$A"
"$L" pack "$W/cap" "$W/cap.tar"
echo "capture packed: $W/cap.tar"

echo "== 3. tooth: the same capture with one byte of the sent source changed in vat 3's journal"
TC=$W/tooth; "$L" restore "$W/cap" "$TC"
off=$(grep -abo 'clicks + 2' "$TC/j.3" | head -1 | cut -d: -f1)
printf '3' | dd of="$TC/j.3" bs=1 seek=$((off + 9)) conv=notrunc 2>/dev/null
"$L" start "$TC"; sleep 8
grep -a 'replay diverged' "$TC/vat.3.log" | tail -1 || echo "(no divergence reported)"
"$L" stop "$TC"
