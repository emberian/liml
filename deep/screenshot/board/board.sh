#!/bin/sh
# Run pieces of the board scenario in one system directory on this machine.  This script starts and
# signals processes (by PID file only), injects the outside world's messages and copies files; it
# decides nothing about what the vats do.
#   board.sh CMD RUN [ARGS]      RUN is a name; the system directory is <root>/runs/RUN
# The root is the parent of this script's directory; the binaries are in <root>/bin.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
bin=$root/bin
cmd=$1; run=$2; shift 2
D=$root/runs/$run
t() { "$bin/board_tool" "$@"; }
inj() { t inject "$D" "$@"; }
# start vat ID detached, with a PID file; extra arguments are VAR=VALUE settings
start1() {
  id=$1; shift
  env "$@" VAT_ID="$id" VAT_DIR="$D" nohup "$bin/board" >> "$D/vat.$id.log" 2>&1 &
  echo $! > "$D/vat.$id.pid"
}
# signal vats by the PIDs recorded when they were started
sig() {
  s=$1; shift
  for id in "$@"; do
    if [ -f "$D/vat.$id.pid" ]; then kill -"$s" "$(cat "$D/vat.$id.pid")" 2>/dev/null || true; fi
  done
}
case "$cmd" in
  fresh)   # an empty system
    case "$run" in ""|*/*|.*) echo "bad run name" >&2; exit 2 ;; esac
    rm -rf "$D"; mkdir -p "$D/spool" ;;
  start)   # harbor, rail, panel
    for id in 1 2 3; do start1 $id "$@"; done ;;
  start1)  start1 "$@" ;;
  sig)     sig "$@" ;;
  gone)    # after a kill: forget the PID files
    for id in "$@"; do rm -f "$D/vat.$id.pid"; done ;;
  first)   # configure, publish, click harbor, refresh
    inj 1 1 1 10; inj 2 1 1 20; inj 3 1 2; t settle "$D"
    inj 1 2 11; inj 2 2 21; t settle "$D"
    inj 3 6 1; t settle "$D"
    inj 3 7; t settle "$D" ;;
  mid)     # rail stops running; two clicks on rail; a harbor bulletin for the replaced route
    sig STOP 2
    inj 3 6 2; t settle "$D" 2
    inj 3 6 2; t settle "$D" 2
    inj 1 2 12; t settle "$D" 2 ;;
  rest)    # refresh, rail publishes, click harbor, harbor publishes
    t settle "$D"
    inj 3 7; t settle "$D"
    inj 2 2 22; t settle "$D"
    inj 3 6 1; t settle "$D"
    inj 1 2 13; t settle "$D" ;;
  all)     # the same inputs with nothing stopped
    "$0" first "$run"
    inj 3 6 2; t settle "$D"; inj 3 6 2; t settle "$D"; inj 1 2 12; t settle "$D"
    "$0" rest "$run" ;;
  capture) # stop the processes where they stand, copy the logs (journals and spool), kill the processes
    sig STOP 1 2 3
    tar -C "$D" --exclude='.tmp.*' -cf "$root/runs/$1.tar" j.1 j.2 j.3 spool
    sig KILL 1 2 3; rm -f "$D"/vat.*.pid ;;
  restore) # a system directory holding exactly a capture
    case "$run" in ""|*/*|.*) echo "bad run name" >&2; exit 2 ;; esac
    rm -rf "$D"; mkdir -p "$D"; tar -C "$D" -xf "$root/runs/$1.tar" ;;
  early)   # tooth: keep a copy of rail's and the user's logs as they are now
    mkdir -p "$D.early/spool"; cp "$D/j.2" "$D.early/"; cp "$D"/spool/2.* "$D"/spool/255.* "$D.early/spool/" ;;
  mixed)   # tooth: a capture made of the panel's and harbor's logs now and rail's and the user's from `early`
    M=$root/runs/$1; rm -rf "$M"; mkdir -p "$M/spool"
    cp "$D/j.1" "$D/j.3" "$M/"; cp "$D"/spool/1.* "$D"/spool/3.* "$M/spool/"
    cp "$D.early/j.2" "$M/"; cp "$D.early"/spool/* "$M/spool/"
    tar -C "$M" -cf "$root/runs/$1.tar" j.1 j.2 j.3 spool ;;
  flip)    # tooth: change one byte of a journal: flip ID OFFSET MASK
    python3 -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[int(sys.argv[2])]^=int(sys.argv[3]); open(p,"wb").write(b)' "$D/j.$1" "$2" "$3" ;;
  sums)    # the journals, by hash
    for id in 1 2 3; do printf 'j.%s %s\n' $id "$( (sha256sum < "$D/j.$id" 2>/dev/null || shasum -a 256 < "$D/j.$id") | cut -c1-16)"; done ;;
  halt)    sig KILL 1 2 3; rm -f "$D"/vat.*.pid ;;
  tool)    tl=$1; shift; t "$tl" "$D" "$@" ;;
  logs)    cat "$D"/vat.*.log 2>/dev/null || true ;;
  *) echo "unknown command $cmd" >&2; exit 2 ;;
esac
