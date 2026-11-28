#!/bin/bash
# Start the vat on JOURNAL, feed it the lines of INPUTS one at a time, wait
# until it has answered all of them (so it is blocked in recv waiting for the
# next input), then kill -9 it by the PID recorded when it was started.
#   run-until-killed.sh VAT JOURNAL INPUTS OUT
set -euo pipefail
vat=$1 journal=$2 inputs=$3 out=$4
dir=$(mktemp -d "${TMPDIR:-/tmp}/vat-run.XXXXXX")
mkfifo "$dir/in"
exec 3<>"$dir/in"                 # read-write: never blocks, never EOF
: > "$out"
VAT_JOURNAL=$journal "$vat" <&3 >"$out" &
echo $! > "$dir/vat.pid"
want=$(wc -l < "$inputs")
cat "$inputs" >&3
for _ in $(seq 1 100); do
  [ "$(wc -l < "$out")" -ge "$want" ] && break
  sleep 0.1
done
[ "$(wc -l < "$out")" -ge "$want" ] || { echo "vat did not answer" >&2; kill -9 "$(cat "$dir/vat.pid")"; exit 1; }
pid=$(cat "$dir/vat.pid")
kill -9 "$pid"
wait "$pid" 2>/dev/null || echo "vat (pid $pid) killed with SIGKILL after $want turns"
exec 3>&-
rm -rf "$dir"
