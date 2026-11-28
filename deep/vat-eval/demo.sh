#!/bin/bash
# Kill and resume of a CakeML image that compiles and installs new code while it runs
# (the bootstrapped compiler's REPL: every declaration typed is compiled in the image and
# installed with Eval).  Run from a third machine with ssh access to both.
#   A = machine A (x86-64 Linux): runs the first declarations, is killed with SIGKILL in the
#       middle of a declaration
#   B = machine B (a different x86-64 Linux machine): resumes from A's journal
# Only the journal file crosses from A to B.  Both link the same cake.S with basis_ffi.c and
# replay_ffi.c.
#
#   LIML_A, LIML_B          ssh names of the two machines
#   LIML_A_DIR, LIML_B_DIR  working directories on them (created)
#   LIML_A_RELEASE          directory on A holding cake.S, config_enc_str.txt, repl_boot.cml
#   LIML_SCRATCH            scratch directory on this machine
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
A=${LIML_A:?}; Adir=${LIML_A_DIR:?}; Arel=${LIML_A_RELEASE:?}
B=${LIML_B:?}; Bdir=${LIML_B_DIR:?}
M=${LIML_SCRATCH:?}
mkdir -p "$M"; rm -f "$M"/*.journal "$M"/*.out "$M"/*.in

cat > "$M/first.in" <<'EOF'
val counter = Ref 0;
fun bump n = (counter := !counter + n; !counter);
val hist = Ref [fn x => x + 0];
fun learn k = (hist := (fn x => x * k + !counter) :: !hist; List.length (!hist));
bump 5;
learn 3;
bump 7;
learn 10;
EOF
partial='fun tw'                  # typed on A, journaled, then A is killed
cat > "$M/second.in" <<'EOF'
ice x = bump x + bump x;
fun apply_all x = List.map (fn f => f x) (!hist);
apply_all 1;
twice 100;
apply_all 2;
!counter;
EOF
src="build.sh run-until-killed.sh basis_ffi.c basis_rename.h replay_ffi.c"
quiet='GNU-stack\|deprecated'
say() { printf '\n== %s\n' "$*"; }

say "build on A and on B (same cake.S, same C files)"
ssh "$A" "mkdir -p $Adir/src"; ssh "$B" "mkdir -p $Bdir/src"
(cd "$here" && rsync -a $src "$A:$Adir/src/" && rsync -a $src "$B:$Bdir/src/")
ha=$(ssh "$A" "sha256sum < $Arel/cake.S")
hb=$(ssh "$B" "sha256sum < $Bdir/cake.S 2>/dev/null" || true)
[ "$ha" = "$hb" ] || ssh "$A" "cat $Arel/cake.S" | ssh "$B" "cat > $Bdir/cake.S"
ssh "$A" "cd $Adir && rm -rf *.journal *.out *.err && cp $Arel/config_enc_str.txt $Arel/repl_boot.cml . &&
          sh src/build.sh $Arel/cake.S . 2>&1 | grep -v '$quiet'; uname -srm; sha256sum < $Arel/cake.S"
ssh "$B" "cd $Bdir && rm -rf run bad1 bad2 rep && mkdir run bad1 bad2 rep &&
          sh src/build.sh cake.S . 2>&1 | grep -v '$quiet'; uname -srm; sha256sum < cake.S"

say "control: one uninterrupted session on A (start-up output cut: last 15 lines)"
scp -q "$M/first.in" "$M/second.in" "$A:$Adir/"
ssh "$A" "cd $Adir && (cat first.in; printf '%s' '$partial'; cat second.in) | REPLAY_JOURNAL=control.journal ./cake --repl" > "$M/control.out"
tail -n 15 "$M/control.out"; echo

say "A: start, type the first declarations and the beginning of the next, then kill -9"
ssh "$A" "cd $Adir && src/run-until-killed.sh ./cake a.journal first.in a.out '$partial'"
scp -q "$A:$Adir/a.out" "$M/a.out"
tail -n 9 "$M/a.out"; echo

say "move: the journal, and nothing else, goes from A to B"
scp -q "$A:$Adir/a.journal" "$M/a.journal"
for d in run bad1 bad2 rep; do scp -q "$M/a.journal" "$B:$Bdir/$d/a.journal"; done
ssh "$B" "cd $Bdir/run && ls -A && wc -c < a.journal && sha256sum < a.journal"

say "B: start the image on the journal, then type the rest"
ssh "$B" "cd $Bdir/run && REPLAY_JOURNAL=a.journal ../cake --repl" < "$M/second.in" | tee "$M/b.out"; echo

say "check: A's output followed by B's output is the control's output"
cat "$M/a.out" "$M/b.out" | cmp - "$M/control.out" && echo "A ++ B equals control ($(($(wc -c < "$M/control.out"))) bytes)"

say "B again with REPLAY_OUTPUT=repeat: replayed writes are performed again"
ssh "$B" "cd $Bdir/rep && REPLAY_OUTPUT=repeat REPLAY_JOURNAL=a.journal ../cake --repl" < "$M/second.in" > "$M/rep.out"
cmp "$M/rep.out" "$M/control.out" && echo "B alone equals control"

say "tooth 1: one byte of a recorded reply changed in the middle (bump 5 becomes bump 4)"
ssh "$B" "cd $Bdir/bad1 && off=\$(grep -abo 'bump 5;' a.journal | head -n 1 | cut -d: -f1) &&
          printf 4 | dd of=a.journal bs=1 seek=\$((off + 5)) conv=notrunc 2>/dev/null &&
          REPLAY_JOURNAL=a.journal ../cake --repl; echo \"exit code \$?\"" < "$M/second.in" 2>&1 | tee "$M/bad1.out"
grep -q 'replay mismatch' "$M/bad1.out" && grep -q 'exit code 5' "$M/bad1.out" && echo "tooth 1 ok: the replay stops"

say "tooth 2: one byte of the last input changed (fun tw becomes fun tv)"
ssh "$B" "cd $Bdir/bad2 && off=\$(grep -abo '$partial' a.journal | tail -n 1 | cut -d: -f1) &&
          printf v | dd of=a.journal bs=1 seek=\$((off + 5)) conv=notrunc 2>/dev/null &&
          REPLAY_JOURNAL=a.journal ../cake --repl" < "$M/second.in" 2>&1 | tee "$M/bad2.out"; echo
if cat "$M/a.out" "$M/bad2.out" | cmp -s - "$M/control.out"; then echo "TOOTH FAILED: corrupted journal gave the control output"; exit 1
else echo "tooth 2 ok: the corrupted journal gives a different continuation"; fi
