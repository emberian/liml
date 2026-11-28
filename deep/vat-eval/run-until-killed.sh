#!/bin/bash
# Start the image on JOURNAL with the REPL's standard input held open, feed it the
# lines of INPUTS, wait until it has answered them and is blocked reading, optionally
# feed PARTIAL (the beginning of a declaration, no newline) and wait until those bytes
# are journaled, then kill -9 the image by the PID recorded when it was started.
#   run-until-killed.sh IMAGE JOURNAL INPUTS OUT [PARTIAL]
set -euo pipefail
image=$1 journal=$2 inputs=$3 out=$4 partial=${5:-}
dir=$(mktemp -d ./run.XXXXXX)
mkfifo "$dir/in"
exec 3<>"$dir/in"                 # read-write: never blocks, never end of file
: > "$out"
REPLAY_JOURNAL=$journal "$image" --repl <&3 3<&- >"$out" 2>"$out.err" &
echo $! > "$dir/image.pid"
pid=$(cat "$dir/image.pid")
size() { stat -c %s "$journal" 2>/dev/null || echo 0; }
# blocked reading: the journal has not grown for a second and the output ends with the prompt
settle() {
  local last=-1 now
  for _ in $(seq 1 120); do
    now=$(size)
    if [ "$now" = "$last" ] && [ "$(tail -c 2 "$out")" = "> " ]; then return 0; fi
    last=$now; sleep 1
  done
  echo "image did not settle" >&2; kill -9 "$pid"; exit 1
}
settle                             # start-up finished, first prompt shown
cat "$inputs" >&3
sleep 1; settle
if [ -n "$partial" ]; then
  before=$(size)
  printf '%s' "$partial" >&3
  for _ in $(seq 1 100); do [ "$(size)" -gt "$before" ] && break; sleep 0.1; done
  [ "$(size)" -gt "$before" ] || { echo "partial input was not read" >&2; kill -9 "$pid"; exit 1; }
  sleep 1
fi
kill -9 "$pid"
wait "$pid" 2>/dev/null || echo "image (pid $pid) killed with SIGKILL; journal $(size) bytes"
exec 3>&-
rm -rf "$dir"
