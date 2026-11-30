#!/bin/bash
# The living display captured while it runs and the user keeps clicking, restored live on another
# machine and frozen, and both given the same clicks.  No person needed; `living.sh front` is the
# same thing with a person.
#
#   demo.sh [WORKDIR]        DEMO_REMOTE=host runs the live restore on another machine (built there
#                            from the assembly for that machine); without it, here.
#
# 1. A fresh system of seven vats (compositor, clock, counter, feed, text field, switch, second
#    counter).  A user clicks the pad and types; the clock and the feed tick.
# 2. While a second user process keeps clicking the pad and ticking, `living_tool cut` injects one
#    marker per vat and copies every journal and spool file by file, cutting each at its first
#    record/message of the marker's colour (vatMarker.ccJ / ccG).  Nothing is stopped.
# 3. Tooth A: a copy of the same running system's files made without markers (the spool, then the
#    journals, as `cp -r` might) is checked for messages consumed but never sent inside the copy.
# 4. The capture is restored twice: live (the vats run again on it: elsewhere if DEMO_REMOTE) and
#    frozen (the same files, no vats).  Before any new input the live one already moves: messages
#    that were in flight at the cut are delivered.
# 5. Both get the same clicks and ticks.  The frozen one shows exactly the capture; the live one's
#    pad counts the clicks and its clock moves.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
W=${1:-$(mktemp -d "${TMPDIR:-/tmp}/living-demo.XXXXXX")}
mkdir -p "$W"
BIN=$W/bin; export BIN
"$here/build.sh" "$BIN" > /dev/null
L="$here/living.sh"
T="$BIN/living_tool"
screen() { "$T" screen "$1" > "$1.scr"; python3 "$here/../display/screen.py" "$1.scr"; }
bytes() { od -An -tu1 | tr -s ' \n' ' '; }
press() { # press and release at column $2, row $3 (from 0) in system $1
  set -- "$1" $(printf '\033[<0;%d;%dM\033[<0;%d;%dm' $(($2+1)) $(($3+1)) $(($2+1)) $(($3+1)) | bytes)
  local d=$1; shift; "$T" inject "$d" 1 1 $# "$@"; }
typ() { local d=$1; set -- $(printf '%s' "$2" | bytes); "$T" inject "$d" 1 1 $# "$@"; }
tick() { "$T" inject "$1" 2 7 "$2" "$3" "$4"; "$T" inject "$1" 4 7 "$2" "$3" "$4"; }
settle() { "$BIN/board_tool" settle "$1" > /dev/null; }
pending() { "$BIN/board_tool" pending "$1" | tail -1; }

A=$W/a
echo "== 1. a fresh living display; the user clicks the pad twice, types, the clock ticks"
"$L" fresh "$A"
press "$A" 6 6; press "$A" 6 6; press "$A" 6 13; typ "$A" "alive"; tick "$A" 10 0 0; tick "$A" 10 0 1
settle "$A"
screen "$A" | sed -n '1,16p'

echo "== 2. capture while a user process keeps clicking the pad and the clock keeps ticking"
(
  s=2
  for i in $(seq 1 40); do press "$A" 6 6; if [ $((i % 4)) = 0 ]; then tick "$A" 10 0 $s; s=$((s+1)); fi; sleep 0.03; done
) &
echo $! > "$W/clicker.pid"
sleep 0.4
"$T" cut "$A" "$W/cap"
# tooth A: the same running system copied without markers, the spool first, then the journals
mkdir -p "$W/naive/spool"; cp "$A"/spool/[0-9]* "$W/naive/spool/"; sleep 0.2; cp "$A"/j.* "$W/naive/"
wait "$(cat "$W/clicker.pid")" 2>/dev/null || true
rm -f "$W/clicker.pid"
settle "$A"
"$L" stop "$A"
echo "-- the original, after the clicker finished (it went on running after the cut):"
screen "$A" | sed -n '3p;7p'

echo "== 3. tooth A: a copy without markers"
python3 - "$W/naive" <<'P'
import os, sys
d = sys.argv[1]
spool = set(os.listdir(os.path.join(d, "spool")))
bad = 0
for f in os.listdir(d):
    if not f.startswith("j."): continue
    b = open(os.path.join(d, f), "rb").read()
    for i in range(0, len(b) - 63, 64):
        s, x = b[i + 1], b[i + 2] + 256 * b[i + 3]
        if f"{s}.{x}" not in spool: bad += 1
print(f"naive copy: {bad} consumed message(s) that no spool file of the copy holds (0 means this copy happened to be consistent)")
P
python3 - "$W/cap" <<'P'
import os, sys
d = sys.argv[1]
spool = set(os.listdir(os.path.join(d, "spool")))
bad = 0
for f in os.listdir(d):
    if not f.startswith("j."): continue
    b = open(os.path.join(d, f), "rb").read()
    for i in range(0, len(b) - 63, 64):
        s, x = b[i + 1], b[i + 2] + 256 * b[i + 3]
        if f"{s}.{x}" not in spool: bad += 1
print(f"marker capture: {bad} consumed message(s) missing from its spool (vatMarker.marker_copy: always 0)")
P

echo "== 4. restore: live and frozen"
F=$W/frozen
"$L" restore "$W/cap" "$F"
echo "-- the capture as a picture (frozen restore, no vats):"
screen "$F" | sed -n '1,16p'
echo "in flight at the cut: $(pending "$F")"
if [ -n "${DEMO_REMOTE:-}" ]; then
  R=$(ssh "$DEMO_REMOTE" 'mktemp -d /var/tmp/living-demo.XXXXXX')
  ssh "$DEMO_REMOTE" "mkdir -p $R/src/living $R/src/screenshot/board $R/src/display"
  scp -q "$here"/build.sh "$here"/living.sh "$here"/living_tool.c "$here"/living.*.S "$DEMO_REMOTE:$R/src/living/"
  scp -q "$here/../screenshot/board/board_ffi.c" "$here/../screenshot/board/board_tool.c" "$DEMO_REMOTE:$R/src/screenshot/board/"
  scp -q "$here/../display/screen.py" "$DEMO_REMOTE:$R/src/display/"
  "$L" pack "$W/cap" "$W/cap.tar"; scp -q "$W/cap.tar" "$DEMO_REMOTE:$R/"
  rsh() { ssh "$DEMO_REMOTE" "cd $R && export BIN=$R/bin && $*"; }
  rsh "sh src/living/build.sh $R/bin > /dev/null && uname -nm"
  rsh "src/living/living.sh unpack cap.tar cap && src/living/living.sh restore cap live && src/living/living.sh start live"
  rsh "bin/board_tool settle live > /dev/null; bin/living_tool screen live > live.scr; python3 src/display/screen.py live.scr" | sed -n '3p;7p' | sed 's/^/remote, no input yet: /'
  pb=$(printf '\033[<0;7;7M\033[<0;7;7m' | bytes); set -- $pb; pn=$#
  for i in 1 2 3; do
    rsh "bin/living_tool inject live 1 1 $pn $pb; bin/living_tool inject live 2 7 11 0 $((10+i)); bin/living_tool inject live 4 7 11 0 $((10+i))"
  done
  rsh "bin/board_tool settle live > /dev/null; bin/living_tool screen live > live.scr; python3 src/display/screen.py live.scr" > "$W/live.screen"
  rsh "src/living/living.sh stop live"
else
  V=$W/live
  "$L" restore "$W/cap" "$V"
  "$L" start "$V"
  settle "$V"
  echo "-- live restore, no input yet (what was in flight has been delivered):"
  screen "$V" | sed -n '3p;7p'
  for i in 1 2 3; do press "$V" 6 6; tick "$V" 11 0 $((10+i)); done
  settle "$V"
  screen "$V" > "$W/live.screen"
  "$L" stop "$V"
fi
for i in 1 2 3; do press "$F" 6 6; tick "$F" 11 0 $((10+i)); done
screen "$F" > "$W/frozen.screen"

echo "== 5. the same three clicks and ticks given to both"
echo "-- live:";   sed -n '3p;7p' "$W/live.screen"
echo "-- frozen:"; sed -n '3p;7p' "$W/frozen.screen"
if cmp -s "$W/live.screen" "$W/frozen.screen"; then
  echo "SAME (unexpected)"; exit 1
else
  echo "DIFFERENT: the live restore went on (clicks counted, clock moved); the frozen one is the picture of the capture"
fi
