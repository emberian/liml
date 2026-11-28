#!/bin/bash
# The display vat, killed and resumed, without a person at the keyboard.
#
#   demo.sh [WORKDIR]
#
# 1. control: one process gets all the input (clicks and keys as the bytes a
#    terminal sends) and is never interrupted.
# 2. a first process gets the first half and is killed with SIGKILL while it
#    waits for more.  Only its journal is kept.
# 3. a second process is started on a copy of that journal ("the other
#    machine": set DEMO_REMOTE=host to really run it on another machine, built
#    there from the assembly for that machine) and gets the second half.
# 4. the screens of 1 and 3 must be the same, cell for cell and colour for
#    colour, and they must show that the click which rewired the pad in the
#    first half still routes the pad's clicks in the second half.
# 5. tooth: with one journal byte changed (the click on the rewire button
#    lands one row lower) the resumed screen must differ.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
M=${1:-$(mktemp -d "${TMPDIR:-/tmp}/display-demo.XXXXXX")}
mkdir -p "$M"
"$here/build.sh" "$M"

press() { printf '\033[<0;%d;%dM\033[<0;%d;%dm' $(($1+1)) $(($2+1)) $(($1+1)) $(($2+1)); }
# first half: click the pad twice (resident 11 counts 2), click the rewire
# button (the pad now belongs to resident 12), click the pad once
{ press 6 3; press 6 3; press 6 7; press 6 3; } > "$M/first.bin"
# second half: click the pad through the hole in the note, click the text
# field, type, click the pad again
{ press 30 4; press 6 10; printf 'still here'; press 6 3; } > "$M/second.bin"

echo "== control: one uninterrupted process"
cat "$M/first.bin" "$M/second.bin" | DISPLAY_JOURNAL="$M/control.journal" "$M/display" > "$M/control.out"
python3 "$here/screen.py" "$M/control.out" --colour > "$M/control.screen"
python3 "$here/screen.py" "$M/control.out" | sed -n '1,12p'

echo "== first process: first half of the input, then kill -9"
mkfifo "$M/in"
exec 3<>"$M/in"
DISPLAY_JOURNAL="$M/a.journal" "$M/display" <&3 > "$M/a.out" &
echo $! > "$M/display.pid"
cat "$M/first.bin" >&3
last=-1
for _ in $(seq 1 100); do
  sleep 0.1
  now=$(wc -c < "$M/a.journal" 2>/dev/null || echo 0)
  [ "$now" -gt 0 ] && [ "$now" = "$last" ] && break
  last=$now
done
pid=$(cat "$M/display.pid")
kill -9 "$pid"
wait "$pid" 2>/dev/null || true
exec 3>&-
echo "killed pid $pid; journal is $(wc -c < "$M/a.journal") bytes ($(( $(wc -c < "$M/a.journal") / 64 )) records)"

echo "== second process: the journal, then the second half of the input"
if [ -n "${DEMO_REMOTE:-}" ]; then
  rdir=$(ssh "$DEMO_REMOTE" 'mktemp -d /var/tmp/display-demo.XXXXXX')
  scp -q "$here/build.sh" "$here/display_ffi.c" "$here"/display.*.S "$M/a.journal" "$M/second.bin" "$DEMO_REMOTE:$rdir/"
  ssh "$DEMO_REMOTE" "cd $rdir && sh build.sh . && uname -nm && DISPLAY_JOURNAL=a.journal ./display < second.bin > b.out"
  scp -q "$DEMO_REMOTE:$rdir/b.out" "$M/b.out"
  echo "(ran on $DEMO_REMOTE in $rdir)"
else
  cp "$M/a.journal" "$M/b.journal"
  DISPLAY_JOURNAL="$M/b.journal" "$M/display" < "$M/second.bin" > "$M/b.out"
fi
python3 "$here/screen.py" "$M/b.out" --colour > "$M/b.screen"
python3 "$here/screen.py" "$M/b.out" | sed -n '1,12p'
if cmp -s "$M/control.screen" "$M/b.screen"; then echo "SAME SCREEN: resumed = uninterrupted"
else echo "DIFFERENT SCREEN"; diff "$M/control.screen" "$M/b.screen" | head; exit 1; fi
grep -q 'r:24 e:24 s:24  :24 1:24 2:24  :24  :24 c:24' "$M/b.screen" && { echo "the pad still shows resident 11: the rewire was lost"; exit 1; }
python3 "$here/screen.py" "$M/b.out" | grep -q 'res 12  clicks 3' || { echo "the pad does not show resident 12 with 3 clicks"; exit 1; }
echo "the pad shows resident 12 with 3 clicks: 1 before the kill, 2 after, none went to resident 11"

echo "== tooth: one journal byte changed (the click on the rewire button misses it)"
python3 - "$M/a.journal" "$M/bad.journal" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
i = b.index(b"\x1b[<0;7;8M")          # the press on the rewire button, column 7 row 8
b[i + 7] = ord("9")                   # row 9: nothing is there, so the pad is never rewired
open(sys.argv[2], "wb").write(b)
PY
DISPLAY_JOURNAL="$M/bad.journal" "$M/display" < "$M/second.bin" > "$M/bad.out"
python3 "$here/screen.py" "$M/bad.out" --colour > "$M/bad.screen"
if cmp -s "$M/control.screen" "$M/bad.screen"; then echo "TOOTH FAILED: the changed journal gave the control screen"; exit 1
else echo "tooth ok: the changed journal gives a different screen"; fi
