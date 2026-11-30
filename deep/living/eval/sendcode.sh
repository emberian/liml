#!/bin/sh
# Send CakeML source to a running vat as messages from the outside world: kind 30 chunks of at most 56
# bytes, then kind 31.  The vat's REPL compiles it when kind 31 arrives.  Reads the source from FILE, or
# from standard input (type or paste it, then ctrl-D).
#   sendcode.sh DIR VAT [FILE]
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tool=${BOARD_TOOL:-$here/bin/board_tool}
D=$1; v=$2; f=${3:--}
tmp=$(mktemp)
cat "$f" > "$tmp"
od -An -tu1 -v "$tmp" | tr -s ' ' '\n' | sed '/^$/d' > "$tmp.b"
total=$(wc -l < "$tmp.b"); off=0
while [ "$off" -lt "$total" ]; do
  set -- $(sed -n "$((off + 1)),$((off + 56))p" "$tmp.b")
  "$tool" inject "$D" "$v" 0 30 $# "$@" >/dev/null
  off=$((off + 56))
done
"$tool" inject "$D" "$v" 0 31 >/dev/null
rm -f "$tmp" "$tmp.b"
echo "sent $total bytes of source to vat $v"
