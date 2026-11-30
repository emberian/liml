#!/bin/sh
# The fork scenario without a person, on the living display: a press before the fork, a fork at a
# marker cut taken while the vats run, two presses in copy a and one in copy b, b enacted.  Then the
# control (b's history, never forked) and the tooth (the gate's lax twin).
#   demo.sh [DIR]     DIR: where the systems go (default: a new directory under /tmp)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
L=$here/../living/living.sh
T=$here/../living/bin
F="python3 $here/fork.py"
W=${1:-$(mktemp -d /tmp/liml-fork.XXXXXX)}
(cd "$here/../living" && ./build.sh >/dev/null)
say() { printf '\n== %s\n' "$*"; }
cleanup() { for d in "$W"/*; do [ -d "$d" ] && "$L" stop "$d" 2>/dev/null; done; true; }
trap cleanup EXIT

run() {  # the scenario on system $W/$1
  D=$W/$1
  "$L" fresh "$D"; "$T/board_tool" settle "$D"
  $F press "$D"
  set -- $($F fork "$D")
  $F press "$1"; $F press "$1"; $F press "$2"
  echo "-- copy a shows:"; $F screen "$1" | sed -n '18p;20p'
  echo "-- copy b shows:"; $F screen "$2" | sed -n '18p;20p'
  $F enact "$2" "$1"
  echo "-- the world log, after ENACT to b (a stopped and deleted):"
  $F log "$D" | sed 's/^/   /'
}

say "strict gate"
run main
say "control: never forked, given b's history (the press before the fork and b's press), then ENACT"
C=$W/control
"$L" fresh "$C"; "$T/board_tool" settle "$C"; $F press "$C"; $F press "$C"
"$T/living_tool" inject "$C" 9 11; "$T/board_tool" settle "$C"
$F world "$C" | sed 's/^/   /'
if [ "$($F log "$W/main")" = "$($F world "$C")" ]; then
  echo "SAME WORLD: the forked and enacted run released exactly what the unforked run releases"
else echo "WORLD DIFFERS"; exit 1; fi

say "tooth: the gate's lax twin (configured lax: it releases each effect on arrival)"
LIVING_LAX=1 run lax
if [ "$($F log "$W/lax")" = "$($F world "$C")" ]; then echo "tooth FAILED"; exit 1
else echo "tooth ok: the world got copy a's presses too; no unforked run on b's history releases that"; fi
