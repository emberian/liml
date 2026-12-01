#!/bin/bash
# Kill and resume, across machines.
#   A   = VAT_A: runs the first inputs, is killed with SIGKILL
#   B1  = VAT_B: resumes from A's journal
#   B2  = this machine: resumes from A's journal
# VAT_A and VAT_B are ssh hosts (each needs cargo and a C compiler driver), or unset: then each is a
# separate directory on this machine and only the kill and the resume are shown, not the change of
# machine or of instruction set.  Only the journal file crosses between machines.  Each machine links
# its own binary from the checked-in output of the in-logic compilation (vat.x64.S / vat.arm8.S) and
# the machine (machine/, Rust).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/../demo-lib.sh"
M=${VAT_SCRATCH:-$(mktemp -d "${TMPDIR:-/tmp}/vat-demo.XXXXXX")}
A=${VAT_A:-local}; Adir=${VAT_A_DIR:-$M/hostA}; [ "$A" = local ] || Adir=${VAT_A_DIR:-liml-vat-demo}
B=${VAT_B:-local}; Bdir=${VAT_B_DIR:-$M/hostB}; [ "$B" = local ] || Bdir=${VAT_B_DIR:-liml-vat-demo}
mkdir -p "$M"; rm -f "$M"/*.journal "$M"/*.out
first=$'+5\n^3\n@\n+1\n'          # inputs A sees before it is killed
second=$'+9\n^6\n+7\n'           # inputs that arrive after the move

say() { printf '\n== %s\n' "$*"; }
say "build on $A, $B and here"
for h in "$A $Adir" "$B $Bdir"; do
  set -- $h
  ship "$1" "$2" deep/vat
  on "$1" "$2" "rm -f *.journal *.out && sh repo/deep/vat/build.sh . && uname -srm"
done
sh "$here/build.sh" "$M"; uname -srm
"$here/../../machine/link.sh" tools "$M"

say "control: one uninterrupted run on $A"
printf '%s' "$first$second" > "$M/all.in"; put "$M/all.in" "$A" "$Adir" all.in
on "$A" "$Adir" "VAT_JOURNAL=control.journal ./vat < all.in" | tee "$M/control.out"

say "A: run on $A, answer the first inputs, then kill -9"
printf '%s' "$first" > "$M/first.in"; put "$M/first.in" "$A" "$Adir" first.in
on "$A" "$Adir" "repo/deep/vat/run-until-killed.sh ./vat a.journal first.in a.out && cat a.out && ls -l a.journal"
get "$A" "$Adir" a.out "$M/a.out"

say "move: copy the journal, and nothing else, off $A"
get "$A" "$Adir" a.journal "$M/a.journal"
put "$M/a.journal" "$B" "$Bdir" a.journal
shasum -a 256 "$M/a.journal"

say "B1: resume on $B from the journal, then the remaining inputs"
printf '%s' "$second" > "$M/second.in"; put "$M/second.in" "$B" "$Bdir" second.in
on "$B" "$Bdir" "VAT_JOURNAL=a.journal ./vat < second.in" | tee "$M/b1.out"
say "B2: resume here ($(uname -m)) from the journal, then the remaining inputs"
cp "$M/a.journal" "$M/b2.journal"
printf '%s' "$second" | VAT_JOURNAL="$M/b2.journal" "$M/vat" | tee "$M/b2.out"

say "check: A's output is a prefix of the control; each resumed run equals the control"
n=$(wc -l < "$M/a.out")
head -n "$n" "$M/control.out" | diff - "$M/a.out" && echo "A prefix ok ($n turns)"
diff "$M/control.out" "$M/b1.out" && echo "B1 ($B) equals control"
diff "$M/control.out" "$M/b2.out" && echo "B2 (here) equals control"

say "tooth: flip one byte of the journal (argument of the second record)"
cp "$M/a.journal" "$M/bad.journal"; "$M/g3" flip "$M/bad.journal" 66 1
printf '%s' "$second" | VAT_JOURNAL="$M/bad.journal" "$M/vat" | tee "$M/bad.out"
if diff "$M/control.out" "$M/bad.out" > /dev/null; then echo "TOOTH FAILED: corrupted journal gave the control output"; exit 1
else echo "tooth ok: the corrupted journal gives a different continuation"; fi
