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
