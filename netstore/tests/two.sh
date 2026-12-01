#!/bin/bash
# Two machines on this host, a hostile wire between them, processes killed with SIGKILL.
#
#   two.sh [WORKDIR] [HOPS] [SEED]
#
# Machine A runs vat 0, machine B runs vat 1 (build/pp: each passes a message on to the other),
# and each machine runs the replicator (build/netstore, derived from netstore/hol) on its log,
# store, network and clock devices. Nothing but the replicators and the wire (g3wire: loses,
# repeats, reorders, damages, cuts short, and forges frames without the key) joins the two
# directories. While HOPS messages cross, each of the four processes is killed with kill -9
# (by its PID file) at random and started again, and the wire is cut for a while. Then:
#   1. every hop happened: each vat's journal acknowledges each message once;
#   2. each machine's replicas of the other's spool and journal are byte for byte the originals;
#   3. the two replicators report the same head for every log, nothing forked, and the
#      segments sealed in each store hold the logs;
#   4. a machine that was away while 60 more messages were exchanged catches up when it returns;
#   5. tooth: on a wire with no key the same forgeries are taken, and a log is frozen as forked;
#   6. a replica whose last record was damaged on disk, on a machine that lost its head cells,
#      is repaired: the log device drops the record, the replicator reads its logs again
#      and takes the record from the other machine.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
W=${1:-$(mktemp -d "${TMPDIR:-/tmp}/ns-two.XXXXXX")}
N=${2:-120}
RANDOM=${3:-1}
T=$here/../machine/target/debug
NS=$here/build/netstore; PP=$here/build/pp
mkdir -p "$W"; rm -rf "$W"/{a,b,c,d,cut,stop,*.pid,*.log}
head -c 32 /dev/urandom > "$W/key"
base=$((21000 + ($$ % 400) * 20))
fail() { echo "FAILED: $*"; stopall; exit 1; }

wire() { ( nohup "$T/g3wire" $((base+$2+2)) "$RANDOM" "$1" "$W/cut" $((base+$2)) $((base+$2+1)) > "$W/wire.log" 2>&1 & echo $! > "$W/wire.pid" ); }
ns() {  # ns MACHINE PORT RELAY [KEYFILE]
  ( export G3_DIR=$W/$1 G3_VAT=4294967295 G3_CONSOLE=1 G3_VIDEO=none G3_NET=$2 G3_NET_PEERS=127.0.0.1:$3
    [ -n "${4:-}" ] && export G3_NET_KEY=$4
    nohup "$NS" >> "$W/ns-$1.log" 2>&1 & echo $! > "$W/ns-$1.pid" ); }
vat() { ( G3_DIR=$W/$1 G3_VAT=$2 G3_NET=off nohup "$PP" >> "$W/vat-$1.log" 2>&1 & echo $! > "$W/vat-$1.pid" ); }
k9() { [ -f "$W/$1.pid" ] && kill -9 "$(cat "$W/$1.pid")" 2>/dev/null; true; }
stopall() { touch "$W/stop"; for p in "$W"/*.pid; do [ -f "$p" ] && kill -9 "$(cat "$p")" 2>/dev/null; done; sleep 0.2; rm -f "$W/stop" "$W"/*.pid; }
acks() { "$T/g3" wlog "$1" 2>/dev/null | grep -c 'bytes 01' || true; }
same() { cmp -s "$1" "$2"; }
synced() { same "$W/$1/out/0.g3s" "$W/$2/out/0.g3s" && same "$W/$1/out/1.g3s" "$W/$2/out/1.g3s" && same "$W/$1/j/0.g3j" "$W/$2/rj/0.g3j" && same "$W/$2/j/1.g3j" "$W/$1/rj/1.g3j"; }
heads() { grep -v '^!' "$W/$1/disk/ns/status" 2>/dev/null | awk '{print $1, $2, $3}' | sort; }
await() { local n=$1; shift; for _ in $(seq 1 "$n"); do "$@" && return 0; sleep 0.1; done; return 1; }

# ---- 1 to 3: the hostile wire, kills, a partition ----
mkdir -p "$W/a" "$W/b"
wire hostile 0
ns a $((base)) $((base+2)) "$W/key"; ns b $((base+1)) $((base+2)) "$W/key"
vat a 0; vat b 1
"$T/g3" winject "$W/a" 0 "$N 1 start" > /dev/null
kills=0; cuts=0
want_a=$((1 + N / 2)); want_b=$((N / 2))
for round in $(seq 1 3000); do
  [ "$(acks "$W/a/j/0.g3j")" -ge "$want_a" ] && [ "$(acks "$W/b/j/1.g3j")" -ge "$want_b" ] && break
  case $((RANDOM % 40)) in
    0) k9 ns-a; ns a $((base)) $((base+2)) "$W/key"; kills=$((kills+1));;
    1) k9 ns-b; ns b $((base+1)) $((base+2)) "$W/key"; kills=$((kills+1));;
    2) k9 vat-a; vat a 0; kills=$((kills+1));;
    3) k9 vat-b; vat b 1; kills=$((kills+1));;
    4) [ $cuts -lt 3 ] && { touch "$W/cut"; sleep 0.5; rm -f "$W/cut"; cuts=$((cuts+1)); };;
  esac
  sleep 0.1
done
[ "$(acks "$W/a/j/0.g3j")" = "$want_a" ] && [ "$(acks "$W/b/j/1.g3j")" = "$want_b" ] ||
  fail "hops: vat 0 acknowledged $(acks "$W/a/j/0.g3j") of $want_a, vat 1 $(acks "$W/b/j/1.g3j") of $want_b"
dup=$( (for m in a/j/0 b/j/1; do "$T/g3" wlog "$W/$m.g3j" | grep 'bytes 01' | awk '{print $4}' | cut -c1-10; done) | sort | uniq -d | wc -l | tr -d ' ')
[ "$dup" = 0 ] || fail "a message was acknowledged twice"
echo "1. $N hops across the wire, each acknowledged once; $kills kills with SIGKILL, $cuts partitions"
await 300 synced a b || fail "the replicas are not the originals"
echo "2. replicas are the originals, byte for byte: A's spool and journal at B ($(acks "$W/b/rj/0.g3j") deliveries), B's at A"
samehead() { [ -n "$(heads a)" ] && [ "$(heads a)" = "$(heads b)" ]; }
await 100 samehead || { heads a; heads b; fail "the replicators do not report the same heads"; }
grep -q FORK "$W"/a/disk/ns/status "$W"/b/disk/ns/status && fail "a log is marked forked on a keyed wire"
segs=$(ls "$W/b/disk/ns/seg" | wc -l | tr -d ' ')
[ "$segs" -gt 0 ] || fail "no segment was sealed"
k9 wire; sleep 0.3
echo "3. same head for each of $(heads a | wc -l | tr -d ' ') logs on both machines, none forked; $segs segments sealed in B's store; $(tail -1 "$W/wire.log" 2>/dev/null)"
heads a | sed 's/^/     /'

# ---- 4: a machine that was away ----
k9 ns-b; k9 vat-b; rm -f "$W/ns-b.pid" "$W/vat-b.pid"
"$T/g3" winject "$W/a" 0 "60 0 alone" > /dev/null         # vat 0 passes it to itself sixty times
for _ in $(seq 1 100); do [ "$(acks "$W/a/j/0.g3j")" -ge $((want_a + 61)) ] && break; sleep 0.1; done
[ "$(acks "$W/a/j/0.g3j")" = $((want_a + 61)) ] || fail "vat 0 alone: $(acks "$W/a/j/0.g3j") acknowledged"
before=$(acks "$W/b/rj/0.g3j")
wire clean 0
ns b $((base+1)) $((base+2)) "$W/key"
await 300 synced a b || fail "the machine that was away did not catch up"
await 100 samehead || fail "after the catch-up the heads differ"
echo "4. B was away while A's journal grew from $before to $(acks "$W/a/j/0.g3j") deliveries; back, it holds all of it, same heads"

# ---- 6 (uses this state): a damaged replica ----
stopall
size=$(wc -c < "$W/b/rj/0.g3j"); "$T/g3" flip "$W/b/rj/0.g3j" $((size - 3)) 1   # the last record's bytes; its checksum too
rm -rf "$W/b/disk/ns"                                     # B forgets its head cells: it must read its logs again
wire clean 0
ns a $((base)) $((base+2)) "$W/key"; ns b $((base+1)) $((base+2)) "$W/key"
await 300 synced a b || fail "a damaged replica was not repaired"
await 100 samehead || fail "after the repair the heads differ"
grep -q FORK "$W"/a/disk/ns/status "$W"/b/disk/ns/status && fail "the repair was taken for a fork"
echo "6. B's replica of A's journal damaged in its last record and B's head cells deleted: read again, repaired from A, same heads"
stopall

# ---- 5: tooth: no key ----
mkdir -p "$W/c" "$W/d"
( nohup "$T/g3wire" $((base+12)) 7 hostile "$W/cut" $((base+10)) $((base+11)) > "$W/wire2.log" 2>&1 & echo $! > "$W/wire.pid" )
ns c $((base+10)) $((base+12)) ""; ns d $((base+11)) $((base+12)) ""
( G3_DIR=$W/c G3_VAT=0 G3_NET=off nohup "$PP" >> "$W/vat-c.log" 2>&1 & echo $! > "$W/vat-c.pid" )
( G3_DIR=$W/d G3_VAT=1 G3_NET=off nohup "$PP" >> "$W/vat-d.log" 2>&1 & echo $! > "$W/vat-d.pid" )
"$T/g3" winject "$W/c" 0 "40 1 start" > /dev/null
forked2() { grep -q FORK "$W"/c/disk/ns/status "$W"/d/disk/ns/status 2>/dev/null; }
if await 200 forked2; then echo "5. tooth ok: with no key the wire's forgeries are taken: $(grep -h FORK "$W"/[cd]/disk/ns/status | head -1)"
else stopall; fail "TOOTH: the forgeries changed nothing on an unkeyed wire"; fi
stopall
echo "two machines: all passed ($W)"
