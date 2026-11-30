#!/bin/sh
# The upgrade scenario without a person.  Prints what the counter shows after each step.
#   demo.sh                 everything on this machine
#   DEMO_REMOTE=host demo.sh   the last part (resume after a kill) runs on another machine over ssh;
#                              this directory is copied there and built there.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
L=$here/live.sh
cd "$here"
./build.sh >/dev/null
say() { printf '\n== %s\n' "$*"; }

say "old counter (vat 3) and old keeper (vat 7); two presses on [ +1 ]"
$L fresh main; $L add main; $L add main; $L show main

say "replace the keeper's code while everything runs: it now answers an addition with By 2"
$L upgrade main 7 keeperU; $L show main

say "a press on [ +1 ]: the keeper answers By 2, a case the old counter does not have; it keeps waiting"
$L add main; $L show main

say "replace the counter's code: the new code finds the By 2 in the journal and gives it to the pending request"
$L upgrade main 3 counterU; $L show main

say "keep clicking: the counter counts by twos"
$L add main; $L add main; $L show main

say "kill -9 the counter, start the same binary on its journal (another machine if DEMO_REMOTE is set)"
$L kill main 3
if [ -n "${DEMO_REMOTE:-}" ]; then
  $L halt main
  r=liml-upgrade-demo
  ssh "$DEMO_REMOTE" "mkdir -p $r/deep/upgrade $r/deep/screenshot/board"
  rsync -a --exclude bin --exclude runs "$here/" "$DEMO_REMOTE:$r/deep/upgrade/"
  rsync -a "$here/../screenshot/board/board_ffi.c" "$here/../screenshot/board/board_tool.c" \
    "$DEMO_REMOTE:$r/deep/screenshot/board/"
  rsync -a "$here/runs/main" "$DEMO_REMOTE:$r/deep/upgrade/runs/" --exclude 'vat.*.pid'
  ssh "$DEMO_REMOTE" "cd $r/deep/upgrade && ./build.sh >/dev/null && uname -sm &&
    ./live.sh start1 main 3 counterU && ./live.sh start1 main 7 keeperU && ./live.sh wait main &&
    ./live.sh show main && ./live.sh add main && ./live.sh show main && ./live.sh halt main"
else
  $L start1 main 3 counterU; $L wait main; $L show main
  $L add main; $L show main
  $L halt main
fi

say "tooth 1: the same steps with the lax twin of the new counter, which does not keep what the old code could not read"
$L fresh lax; $L add lax; $L add lax; $L upgrade lax 7 keeperU; $L add lax
$L upgrade lax 3 counterL; $L show lax
$L add lax; $L show lax
$L halt lax

say "tooth 2: the keeper's upgrade record reaches the OLD keeper (it ignores it), which then answers a request with Yes"
$L fresh early; $L early early 7; $L add early; $L show early
say "  ... then the new keeper binary replays that journal: it switches at the record, answers the same request By 2,"
say "      and the transport refuses the different message at the same spool index"
$L swap early 7 keeperU
sleep 2
grep -h 'replay\|differ\|spool' "$here/runs/early/vat.7.log" | tail -3 || true
$L halt early
