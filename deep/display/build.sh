#!/bin/sh
# Link the display binary for this machine from the checked-in output of the in-logic compilation.
#   build.sh [OUTDIR]     (default: this directory)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here}
case "$(uname -m)" in
  arm64|aarch64) arch=arm8 ;;
  x86_64|amd64)  arch=x64 ;;
  *) echo "unsupported machine $(uname -m)" >&2; exit 2 ;;
esac
mkdir -p "$out"
${CC:-cc} -O2 -c "$here/display_ffi.c" -o "$out/display_ffi.o"
${CC:-cc} "$here/display.$arch.S" "$out/display_ffi.o" -o "$out/display" 2>&1 | grep -v 'GNU-stack\|deprecated' || true
test -x "$out/display"
echo "built $out/display ($arch)"
