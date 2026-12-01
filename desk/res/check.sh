#!/bin/sh
# Parse desk/res/*.res with the resident language's own parser (res/hol/resTextScript.sml, derived to
# CakeML and compiled natively).  Prints the number of items and where parsing stopped, if it did.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$here/../..
arch=$(uname -m | sed 's/arm64/arm8/;s/aarch64/arm8/;s/x86_64/x64/'); cake=$root/res/build/$arch
tmp=${TMPDIR:-/tmp}/desk-res-check.$$; mkdir -p "$tmp"
"${CARGO_TARGET_DIR:-$root/machine/target}/release/res-derive" "$tmp/p.cml" "$root/res/derive/prelude.cml" \
  "$root/res/hol/resBaseScript.sml" "$root/res/hol/resSyntaxScript.sml" "$root/res/hol/resTextScript.sml"
cat "$tmp/p.cml" "$here/parse-check.cml" > "$tmp/all.cml"
CML_HEAP_SIZE=2000 CML_STACK_SIZE=1000 "$cake/cake" --target=$arch < "$tmp/all.cml" > "$tmp/all.S"
cc "$tmp/all.S" "$cake/basis_ffi.o" -o "$tmp/check" -lm 2>/dev/null
cat "$here/toolbox.res" "$here/living.res" "$here/notes.res" "$here/desk.res" | CML_HEAP_SIZE=2000 CML_STACK_SIZE=1000 "$tmp/check"
rm -r "$tmp"
