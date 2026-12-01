#!/bin/bash
# Capture a running three-vat interface on one machine and restore it on another, live and frozen.
#   BOARD_A=<host> BOARD_A_DIR=<dir on A> BOARD_B=<host> BOARD_B_DIR=<dir on B> BOARD_SCRATCH=<local dir> demo.sh
# A runs the interface and is captured; B restores it.  The local machine carries the capture across and
# also restores it (so a second instruction set is exercised when it differs from A's).  A and B are ssh
# hosts with cargo and a C compiler driver; with BOARD_A or BOARD_B unset that machine is a separate
# directory on this one (then the capture changes directory, not machine or instruction set).
# Everything the vats do is the CakeML program; this script and board.sh start and signal processes by
# PID file, inject the user's messages, copy files and compare outputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/../../demo-lib.sh"
M=${BOARD_SCRATCH:-$(mktemp -d "${TMPDIR:-/tmp}/board-demo.XXXXXX")}
A=${BOARD_A:-local}; Adir=${BOARD_A_DIR:-$M/hostA}; B=${BOARD_B:-local}; Bdir=${BOARD_B_DIR:-$M/hostB}
onA() { on "$A" "$Adir" "sh src/board.sh $*"; }
onB() { on "$B" "$Bdir" "sh src/board.sh $*"; }
onM() { sh "$M/src/board.sh" "$@"; }
say() { printf '\n== %s\n' "$*"; }
same() { if cmp -s "$1" "$2"; then echo "SAME: $3"; else echo "DIFFERENT: $3"; fi; }
out="$M/out"; mkdir -p "$M/src" "$M/runs" "$out"

say "build on A, on B and here, from the checked-in compiler output"
for h in "$A $Adir" "$B $Bdir"; do
  set -- $h
  ship "$1" "$2" deep/screenshot/board
  on "$1" "$2" "mkdir -p src runs && cp repo/deep/screenshot/board/board.sh src/ && sh repo/deep/screenshot/board/build.sh bin && uname -srm"
done
cp "$here/board.sh" "$M/src/"; sh "$here/build.sh" "$M/bin"; uname -srm

say "CONTROL on A: the whole scenario, never captured (rail is paused over the two clicks, then continued)"
onA fresh control; onA start control
onA first control; onA mid control; onA sig control CONT 2; onA rest control; onA halt control
onA tool control screen | tee "$out/control.screen"
onA sums control | tee "$out/control.sums"

say "A: start harbor, rail, panel; configure; publish; click harbor; refresh"
onA fresh live; onA start live; onA first live
onA tool live screen
say "A: mid-flight: rail stops running; click rail twice; harbor publishes for the route just replaced"
onA mid live
onA tool live screen | tee "$out/a.screen"
echo "-- in flight:"; onA tool live pending
echo "-- the panel's journal:"; onA tool live journal 3

say "CAPTURE on A: stop the three processes, copy journals and spool, kill -9 the processes"
onA capture live cap
get "$A" "$Adir/runs" cap.tar "$M/runs/cap.tar"; put "$M/runs/cap.tar" "$B" "$Bdir/runs" cap.tar
echo "capture: $(tar -tf "$M/runs/cap.tar" | grep -c '[0-9]$') files, $(wc -c < "$M/runs/cap.tar" | tr -d ' ') bytes as a tar, sha256 $(shasum -a 256 < "$M/runs/cap.tar" | cut -c1-16)"

say "FROZEN RESTORE on B: the capture and no processes"
onB restore frozen cap
onB tool frozen screen | tee "$out/frozen.screen"
same "$out/a.screen" "$out/frozen.screen" "the frozen screen on B and the screen on A at the capture"
echo "-- click and refresh the frozen one:"
onB tool frozen inject 3 6 1; onB tool frozen inject 3 7; sleep 1
onB tool frozen screen > "$out/frozen2.screen"
same "$out/frozen.screen" "$out/frozen2.screen" "the frozen screen before and after the clicks"
onB tool frozen pending

say "LIVE RESTORE on B: the same capture and three fresh processes"
onB restore live cap; onB start live; onB tool live settle
onB tool live screen | tee "$out/b.restored.screen"
echo "-- in flight:"; onB tool live pending
echo "-- the panel's journal (5-7: both clicks, the late harbor bulletin; 8-9: rail's two replies):"; onB tool live journal 3
say "B: go on: refresh, rail publishes, click harbor, harbor publishes"
onB rest live; onB halt live
onB tool live screen | tee "$out/b.screen"
onB sums live | tee "$out/b.sums"
same "$out/control.sums" "$out/b.sums" "journals of the three vats, control on A and captured-then-restored on B"
same "$out/control.screen" "$out/b.screen" "screen, control on A and captured-then-restored on B"

say "LIVE RESTORE here ($(uname -m)): the same capture, then the same further inputs"
onM restore live cap; onM start live; onM tool live settle; onM rest live > /dev/null; onM halt live
onM tool live screen > "$out/m.screen"; tail -n 1 "$out/m.screen"
same "$out/control.screen" "$out/m.screen" "screen, control on A and restored here"

say "WHERE RUNS NEED NOT AGREE: the same user inputs on A with rail never paused"
onA fresh free; onA start free; onA all free > /dev/null; onA halt free
onA tool free screen > "$out/free.screen"; onA sums free > "$out/free.sums"
same "$out/control.sums" "$out/free.sums" "journals, control and never-paused"
same "$out/control.screen" "$out/free.screen" "screen, control and never-paused"
diff "$out/control.screen" "$out/free.screen" || true

say "REORDERED DELIVERY: the capture restored on B with every vat taking the highest (sender,index) first"
onB restore high cap; onB start high VAT_ORDER=high; onB tool high settle; onB rest high > /dev/null; onB halt high
onB tool high screen > "$out/high.screen"; onB tool high surface > "$out/high.surface"; onB sums high > "$out/high.sums"
onA tool control surface > "$out/control.surface"
same "$out/control.sums" "$out/high.sums" "journals, control and reordered restore"
same "$out/control.screen" "$out/high.screen" "screen with message names, control and reordered restore"
same "$out/control.surface" "$out/high.surface" "the sequence of things shown, control and reordered restore"
echo "-- rail's journal in the reordered restore:"; onB tool high journal 2
echo "-- the whole scenario on A, never captured, highest first from the start:"
onA fresh chigh; onA start chigh VAT_ORDER=high
onA first chigh > /dev/null; onA mid chigh > /dev/null; onA sig chigh CONT 2; onA rest chigh > /dev/null; onA halt chigh
onA tool chigh surface > "$out/chigh.surface"
same "$out/control.surface" "$out/chigh.surface" "the sequence of things shown, control and highest-first control"

say "KILL INSIDE A TURN on A: the panel exits between the two emits of its first click turn (VAT_DIE_AT=3)"
onA fresh inturn; onA start1 inturn 1; onA start1 inturn 2; onA start1 inturn 3 VAT_DIE_AT=3
onA tool inturn inject 1 1 1 10 > /dev/null; onA tool inturn inject 2 1 1 20 > /dev/null; onA tool inturn inject 3 1 2 > /dev/null; onA tool inturn settle
onA tool inturn inject 1 2 11 > /dev/null; onA tool inturn inject 2 2 21 > /dev/null; onA tool inturn settle
onA tool inturn inject 3 6 1; onA tool inturn settle 3
echo "-- the panel's journal and what it sent before it died:"; onA tool inturn journal 3; onA tool inturn spool 3
onA tool inturn screen
echo "-- restart the panel:"
onA gone inturn 3; onA start1 inturn 3; onA tool inturn settle
onA tool inturn screen
onA tool inturn inject 3 7 > /dev/null; onA tool inturn settle
onA mid inturn > /dev/null; onA sig inturn CONT 2; onA rest inturn > /dev/null; onA halt inturn
onA tool inturn screen > "$out/inturn.screen"; onA sums inturn > "$out/inturn.sums"
same "$out/control.sums" "$out/inturn.sums" "journals, control and panel killed inside a turn"
same "$out/control.screen" "$out/inturn.screen" "screen, control and panel killed inside a turn"

say "KILL AND RESTART the panel on A in the middle (kill -9 after the first inputs), deduplication on"
onA fresh kill; onA start kill; onA first kill > /dev/null
onA sig kill KILL 3; onA gone kill 3; onA start1 kill 3; onA tool kill settle
onA mid kill > /dev/null; onA sig kill CONT 2; onA rest kill > /dev/null; onA halt kill
onA tool kill screen > "$out/kill.screen"
same "$out/control.screen" "$out/kill.screen" "screen, control and panel killed and restarted"

say "TOOTH 1: the same kill and restart with VAT_NODEDUP=1 (emit never suppresses a message already sent)"
onA fresh nodedup; onA start nodedup VAT_NODEDUP=1; onA first nodedup > /dev/null
onA sig nodedup KILL 3; onA gone nodedup 3; onA start1 nodedup 3 VAT_NODEDUP=1; onA tool nodedup settle
onA mid nodedup > /dev/null; onA sig nodedup CONT 2; onA rest nodedup > /dev/null; onA halt nodedup
onA tool nodedup screen | tee "$out/nodedup.screen"
same "$out/control.screen" "$out/nodedup.screen" "screen, control and kill-and-restart without deduplication"

say "TOOTH 2: an inconsistent capture: the panel's log from after rail's bulletin, rail's and the user's from before it"
onA fresh inc; onA start inc
onA tool inc inject 1 1 1 10; onA tool inc inject 2 1 1 20; onA tool inc inject 3 1 2; onA tool inc settle
onA tool inc inject 3 6 2; onA tool inc settle
onA early inc
onA tool inc inject 2 2 77; onA tool inc settle
onA halt inc; onA mixed inc inccap
get "$A" "$Adir/runs" inccap.tar "$M/runs/inccap.tar"; put "$M/runs/inccap.tar" "$B" "$Bdir/runs" inccap.tar
onB restore inc inccap; onB start inc; onB tool inc settle
echo "-- the restored screen:"; onB tool inc screen
echo "-- everything the user ever sent in the restored world:"; onB tool inc spool 255
echo "-- rail's journal in the restored world:"; onB tool inc journal 2
echo "-- refresh the restored world:"; onB tool inc inject 3 7; onB tool inc settle
onB tool inc screen | tail -n 1
echo "-- what rail sent in the restored world:"; onB tool inc spool 2
echo "-- the panel's journal:"; onB tool inc journal 3
onB tool inc pending; onB halt inc

say "TOOTH 3: one byte of the panel's journal changed in the capture (the route of the first click), restored on B"
onB restore flip cap; onB flip flip 3 69 3; onB start flip; onB tool flip settle 3
onB logs flip
onB tool flip screen > "$out/flip.screen"; tail -n 1 "$out/flip.screen"
echo "-- in flight:"; onB tool flip pending
onB halt flip
same "$out/b.restored.screen" "$out/flip.screen" "screen after restore, true capture and capture with one byte changed"
