#!/bin/sh
# Render the desktop scene of scene.cml to a picture, with no window and no vats: the HOL definitions of
# desk/hol are derived to CakeML (res/derive), compiled by the release compiler res/Makefile fetches, and
# their spans are applied by device.cml, a stand-in for machine's framebuffer that exists only here.
#   preview.sh check            (the comparisons of check.cml, printed)
#   preview.sh [OUT.bmp] [SCENE]  SCENE is scene (default), living1 or living2
#                              (default: ./desktop.bmp; `sips -s format png` converts it on a Mac)
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$here/../..
out=${1:-$here/desktop.bmp}; scene=${2:-scene}
arch=$(uname -m | sed 's/arm64/arm8/;s/aarch64/arm8/;s/x86_64/x64/')
cake=$root/res/build/$arch
tmp=${TMPDIR:-/tmp}/desk-preview.$$; mkdir -p "$tmp"
make -s -C "$root/res" "build/$arch/cake" >/dev/null
derive=${CARGO_TARGET_DIR:-$root/machine/target}/release/res-derive
h=$root/desk/hol
"$derive" "$tmp/qd.cml" "$root/res/derive/prelude.cml" "$root/res/hol/resBaseScript.sml" \
  "$root/res/hol/resSyntaxScript.sml" "$root/res/hol/resTextScript.sml" "$root/res/hol/resCodecScript.sml" $h/qdRowScript.sml $h/qdRegionScript.sml $h/qdPictScript.sml \
  $h/qdSurfScript.sml $h/qdTextScript.sml $h/qdFontScript.sml $h/qdDrawScript.sml $h/tbLookScript.sml $h/lvLookScript.sml \
  $h/deskPrimScript.sml
if [ "${1:-}" = check ]; then
  cat "$tmp/qd.cml" "$here/check.cml" > "$tmp/all.cml"
  CML_HEAP_SIZE=1000 CML_STACK_SIZE=500 "$cake/cake" --target=$arch < "$tmp/all.cml" > "$tmp/all.S"
  cc "$tmp/all.S" "$cake/basis_ffi.o" -o "$tmp/check" -lm 2>/dev/null
  "$tmp/check"; rm -r "$tmp"; exit 0
fi
cat "$tmp/qd.cml" "$here/device.cml" "$here/$scene.cml" > "$tmp/all.cml"
CML_HEAP_SIZE=2000 CML_STACK_SIZE=1000 "$cake/cake" --target=$arch < "$tmp/all.cml" > "$tmp/all.S"
cc "$tmp/all.S" "$cake/basis_ffi.o" -o "$tmp/preview" -lm 2>/dev/null
CML_HEAP_SIZE=2000 CML_STACK_SIZE=1000 "$tmp/preview" > "$out"
rm -r "$tmp"
echo "wrote $out"
