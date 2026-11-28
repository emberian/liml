#!/bin/sh
# Link the vat binary and the tools for this machine.  The vat's machine code is the checked-in output of
# the in-logic compilation (board.x64.S / board.arm8.S); board_ffi.c is the trusted transport.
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
${CC:-cc} -O2 -c "$here/board_ffi.c" -o "$out/board_ffi.o"
${CC:-cc} "$here/board.$arch.S" "$out/board_ffi.o" -o "$out/board" 2>&1 | grep -v 'GNU-stack\|deprecated' || true
${CC:-cc} -O2 "$here/board_tool.c" -o "$out/board_tool"
test -x "$out/board" && test -x "$out/board_tool"
echo "built board ($arch) and board_tool"
