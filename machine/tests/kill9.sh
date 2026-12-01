#!/bin/bash
# The machine as a real process on real files, killed with SIGKILL at arbitrary moments.
#
#   kill9.sh [WORKDIR] [MESSAGES] [SEED]
#
# g3probe (a program on the machine's five foreign functions) paints the screen for every
# message it is sent and emits, for each, a frame holding the checksum of the whole screen
# read back. While the outside world sends MESSAGES messages, the process is killed with
# kill -9 (by its PID file) after random delays and started again on the same directory.
# Then:
#   1. exactly once: its journal acknowledges each message once, in order of index;
#   2. the journal is the image: a fresh process given only the journal (its spool deleted)
#      emits byte for byte the spool the killed-and-restarted run left, screen checksums
#      included;
#   3. tooth: with one byte of the journal changed, the machine refuses to run (exit 6).
# Devices: console on, no window (G3_VIDEO=none), so this runs anywhere.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
W=${1:-$(mktemp -d "${TMPDIR:-/tmp}/g3-kill9.XXXXXX")}
N=${2:-60}
RANDOM=${3:-1}
export CARGO_TARGET_DIR="$here/../target"
cargo build -q --manifest-path "$here/../Cargo.toml" -p g3-tools
T=$CARGO_TARGET_DIR/debug
D=$W/machine; rm -rf "$D" "$W/verify" "$W/bad"; mkdir -p "$D"
export G3_CONSOLE=1 G3_VIDEO=none G3_NET=off
start() { ( G3_DIR=$D nohup "$T/g3probe" >> "$W/probe.log" 2>&1 & echo $! > "$W/probe.pid" ); starts=$((starts+1)); }
deliveries() { "$T/g3" wlog "$1/j/0.g3j" 2>/dev/null | grep -c ' 0100' || true; }
starts=0; kills=0
start
for i in $(seq 1 "$N"); do
  "$T/g3" winject "$D" 0 "message $i" > /dev/null
  if [ $((RANDOM % 3)) = 0 ]; then
    sleep "0.0$((RANDOM % 5))"
    kill -9 "$(cat "$W/probe.pid")" 2>/dev/null || true
    kills=$((kills+1))
    start
  fi
done
for _ in $(seq 1 300); do [ "$(deliveries "$D")" -ge "$N" ] && break; sleep 0.1; done
"$T/g3" winject "$D" 0 quit > /dev/null
for _ in $(seq 1 100); do kill -0 "$(cat "$W/probe.pid")" 2>/dev/null || break; sleep 0.1; done
echo "killed $kills times with SIGKILL, started $starts times, $N messages"

got=$("$T/g3" wlog "$D/j/0.g3j" | grep ' 0100' | awk '{print $4}' | cut -c1-8 | tr '\n' ' ')
want=$(for i in $(seq 0 "$N"); do printf '0100%02x01 ' "$i"; done)
if [ "$N" -lt 128 ] && [ "$got" != "$want" ]; then echo "FAILED: the journal does not acknowledge each message exactly once, in order"; echo "$got"; exit 1; fi
echo "1. exactly once: $((N+1)) messages acknowledged, each once (boots journalled: $("$T/g3" wlog "$D/j/0.g3j" | grep -c ' 020001'))"

cp -R "$D" "$W/verify"; rm "$W/verify/out/0.g3s"
G3_DIR=$W/verify "$T/g3probe" >> "$W/probe.log" 2>&1 || { echo "FAILED: the replay stopped with exit $?"; exit 1; }
if cmp -s "$D/out/0.g3s" "$W/verify/out/0.g3s"; then
  echo "2. SAME: a fresh process replaying the journal emits the same $("$T/g3" wlog "$D/out/0.g3s" | wc -l | tr -d ' ') frames, screen checksums included"
else echo "FAILED: the replayed spool differs"; exit 1; fi

cp -R "$D" "$W/bad"
size=$(wc -c < "$W/bad/j/0.g3j"); "$T/g3" flip "$W/bad/j/0.g3j" $((size / 2)) 1
set +e; G3_DIR=$W/bad "$T/g3probe" >> "$W/probe.log" 2>&1; code=$?; set -e
if [ "$code" = 6 ]; then echo "3. tooth ok: a journal with one byte changed is refused (exit 6): $(tail -1 "$W/probe.log")"
else echo "TOOTH FAILED: the changed journal ran (exit $code)"; exit 1; fi

# 4. two desktops from one moment. The directory is copied while nothing runs (one vat: its
#    journal is the cut) and started twice more: once as itself, once as a branch
#    (G3_BRANCH=1). Both rebuild the same screen by replay and then take the same new
#    message; the branch's screen follows, and the effect its program asks for is refused.
fork() { rm -rf "$W/$1"; cp -R "$D" "$W/$1"; "$T/g3" flip "$W/$1/j/0.g3j" 0 0; }
last() { "$T/g3" wlog "$1/out/0.g3s" | tail -1 | awk '{print $4}'; }
for b in trunk branch; do
  fork $b
  ( G3_PROBE_STAY=1 G3_DIR=$W/$b G3_BRANCH=$([ $b = branch ] && echo 1 || echo 0) nohup "$T/g3probe" >> "$W/probe.log" 2>&1 & echo $! > "$W/$b.pid" )
done
for b in trunk branch; do
  "$T/g3" winject "$W/$b" 0 "describe" > /dev/null
  "$T/g3" seat "$W/$b" 2 1 300 200 0 0 2>/dev/null || { sleep 0.3; "$T/g3" seat "$W/$b" 2 1 300 200 0 0; }
done
sleep 1
for b in trunk branch; do "$T/g3" winject "$W/$b" 0 "after the fork" > /dev/null; done
sleep 1
for b in trunk branch; do kill "$(cat "$W/$b.pid")" 2>/dev/null || true; done
a=$(last "$W/trunk"); b=$(last "$W/branch")
cells() { ls "$1/disk/msg" 2>/dev/null | wc -l | tr -d ' '; }
if [ -n "$a" ] && [ "${a:10}" = "${b:10}" ]; then echo "4. SAME screen in trunk and branch after the same message (checksum ${a:10})"
else echo "FAILED: trunk and branch screens differ: $a $b"; exit 1; fi
t=$(cells "$W/trunk"); c=$(cells "$W/branch"); d=$(cells "$D")
if [ "$t" -gt "$d" ] && [ "$c" = "$d" ]; then echo "   effects: the trunk stored $((t - d)) new cells; the branch was refused and stored none"
else echo "FAILED: cells trunk $t branch $c before $d"; exit 1; fi
"$T/g3" wlog "$W/trunk/j/0.g3j" | grep ' 0202018[0-9a-f]2c01c800' > /dev/null && echo "5. seat 2's press at (300,200) arrived as an input event with the seat in its mods" || { echo "FAILED: no seat event"; exit 1; }
"$T/g3" wlog "$W/trunk/j/0.g3j" | grep ' 0200036d616368696e652066616e746173792d6733' > /dev/null && echo "6. the machine described itself to the program that asked" || { echo "FAILED: no description"; exit 1; }
