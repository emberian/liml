#!/bin/bash
# Kill and resume, across machines.  Run from the Mac.
#   A   = VAT_A (an x86-64 Linux host): runs the first inputs, is killed with SIGKILL
#   B1  = VAT_B (another x86-64 Linux host): resumes from A's journal
#   B2  = this machine (arm64 here, another instruction set): resumes from A's journal
# Only the journal file crosses between machines.  Each machine links its own
# binary from the checked-in output of the in-logic compilation (vat.x64.S / vat.arm8.S) and vat_ffi.c.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
A=${VAT_A:?set VAT_A to an ssh host}; Adir=${VAT_A_DIR:-liml-vat-demo}
B=${VAT_B:?set VAT_B to a second ssh host}; Bdir=${VAT_B_DIR:-liml-vat-demo}
M=${VAT_SCRATCH:?set VAT_SCRATCH to a scratch directory on this machine}
mkdir -p "$M"; rm -f "$M"/*.journal "$M"/*.out
first=$'+5\n^3\n@\n+1\n'          # inputs A sees before it is killed
second=$'+9\n^6\n+7\n'           # inputs that arrive after the move
src="build.sh run-until-killed.sh vat_ffi.c vat.x64.S vat.arm8.S"

say() { printf '\n== %s\n' "$*"; }
say "build on $A, $B and here"
for h in "$A:$Adir" "$B:$Bdir"; do
  ssh "${h%%:*}" "mkdir -p ${h#*:}/src"
  (cd "$here" && rsync -a $src "${h%%:*}:${h#*:}/src/")
  ssh "${h%%:*}" "cd ${h#*:} && rm -f *.journal *.out && sh src/build.sh . && uname -srm"
done
sh "$here/build.sh" "$M"; uname -srm

say "control: one uninterrupted run on $A"
printf '%s' "$first$second" | ssh "$A" "cd $Adir && VAT_JOURNAL=control.journal ./vat" | tee "$M/control.out"

say "A: run on $A, answer the first inputs, then kill -9"
printf '%s' "$first" > "$M/first.in"; scp -q "$M/first.in" "$A:$Adir/first.in"
ssh "$A" "cd $Adir && src/run-until-killed.sh ./vat a.journal first.in a.out && cat a.out && ls -l a.journal"
scp -q "$A:$Adir/a.out" "$M/a.out"

say "move: copy the journal, and nothing else, off $A"
scp -q "$A:$Adir/a.journal" "$M/a.journal"
scp -q "$M/a.journal" "$B:$Bdir/a.journal"
shasum -a 256 "$M/a.journal"

say "B1: resume on $B from the journal, then the remaining inputs"
printf '%s' "$second" | ssh "$B" "cd $Bdir && VAT_JOURNAL=a.journal ./vat" | tee "$M/b1.out"
say "B2: resume here ($(uname -m)) from the journal, then the remaining inputs"
cp "$M/a.journal" "$M/b2.journal"
printf '%s' "$second" | VAT_JOURNAL="$M/b2.journal" "$M/vat" | tee "$M/b2.out"

say "check: A's output is a prefix of the control; each resumed run equals the control"
n=$(wc -l < "$M/a.out")
head -n "$n" "$M/control.out" | diff - "$M/a.out" && echo "A prefix ok ($n turns)"
diff "$M/control.out" "$M/b1.out" && echo "B1 ($B) equals control"
diff "$M/control.out" "$M/b2.out" && echo "B2 (here) equals control"

say "tooth: flip one byte of the journal (argument of the second record)"
python3 - "$M/a.journal" "$M/bad.journal" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read()); b[64 + 2] ^= 1
open(sys.argv[2], "wb").write(b)
PY
printf '%s' "$second" | VAT_JOURNAL="$M/bad.journal" "$M/vat" | tee "$M/bad.out"
if diff "$M/control.out" "$M/bad.out" > /dev/null; then echo "TOOTH FAILED: corrupted journal gave the control output"; exit 1
else echo "tooth ok: the corrupted journal gives a different continuation"; fi
