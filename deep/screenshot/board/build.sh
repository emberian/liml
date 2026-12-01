#!/bin/sh
# Link the vat binary and the tools for this machine.  The vat's machine code is the checked-in output of
# the in-logic compilation (board.x64.S / board.arm8.S); the transport is the machine's multi-vat link
# (machine/, Rust; design/MACHINE.md section 11).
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
m=$here/../../../machine
"$m/link.sh" board "$here/board.$arch.S" "$out/board"
"$m/link.sh" tools "$out"
test -x "$out/board" && test -x "$out/board_tool"
echo "built board ($arch) and board_tool"
