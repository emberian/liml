#!/bin/sh
# Link the display binary for this machine: the checked-in output of the in-logic compilation
# against the machine (machine/, Rust; design/MACHINE.md), and the tool `g3` the demo uses.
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
"$here/../../machine/link.sh" display "$here/display.$arch.S" "$out/display"
echo "built $out/display ($arch)"
