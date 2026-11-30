#!/bin/sh
# Link the five vat binaries and the spool tool for this machine.  Each binary's machine code is the
# checked-in output of the in-logic compilation (deep/hol/upgradec writes <Prog>.<arch>.S); the trusted
# transport is the board's board_ffi.c, unchanged: one process is one vat, a journal per vat, one spool.
#   build.sh [OUTDIR]     (default: ./bin)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
board=$here/../screenshot/board
out=${1:-$here/bin}
case "$(uname -m)" in
  arm64|aarch64) arch=arm8 ;;
  x86_64|amd64)  arch=x64 ;;
  *) echo "unsupported machine $(uname -m)" >&2; exit 2 ;;
esac
mkdir -p "$out"
${CC:-cc} -O2 -c "$board/board_ffi.c" -o "$out/board_ffi.o"
for p in counter1 counterU counterL keeper1 keeperU; do
  ${CC:-cc} "$here/$p.$arch.S" "$out/board_ffi.o" -o "$out/$p" 2>&1 | grep -v 'GNU-stack\|deprecated' || true
  test -x "$out/$p"
done
${CC:-cc} -O2 "$board/board_tool.c" -o "$out/board_tool"
echo "built counter1 counterU counterL keeper1 keeperU ($arch) and board_tool in $out"
