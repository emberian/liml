#!/bin/sh
# Link the living display for this machine: one binary `living` that every vat runs (the in-logic
# compilation of living_prog, deep/hol/livingc, with the multi-vat transport of deep/screenshot/board),
# and the outside world's tool `living_tool`.
#   build.sh [OUTDIR]     (default: ./bin under this directory)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/bin}
case "$(uname -m)" in
  arm64|aarch64) arch=arm8 ;;
  x86_64|amd64)  arch=x64 ;;
  *) echo "unsupported machine $(uname -m)" >&2; exit 2 ;;
esac
mkdir -p "$out"
${CC:-cc} -O2 -c "$here/../screenshot/board/board_ffi.c" -o "$out/board_ffi.o"
${CC:-cc} "$here/living.$arch.S" "$out/board_ffi.o" -o "$out/living" 2>&1 | grep -v 'GNU-stack\|deprecated' || true
${CC:-cc} -O2 -Wall -o "$out/living_tool" "$here/living_tool.c"
${CC:-cc} -O2 -o "$out/board_tool" "$here/../screenshot/board/board_tool.c"
test -x "$out/living" && test -x "$out/living_tool"
echo "built $out/living ($arch)"
