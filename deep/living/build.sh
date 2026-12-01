#!/bin/sh
# Link the living display for this machine: one binary `living` that every vat runs (the in-logic
# compilation of living_prog, deep/hol/livingc) on the machine's multi-vat link, and the outside
# world's tools `living_tool`, `board_tool` and `g3` (machine/, Rust; design/MACHINE.md).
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
m=$here/../../machine
"$m/link.sh" board "$here/living.$arch.S" "$out/living"
"$m/link.sh" tools "$out"
test -x "$out/living" && test -x "$out/living_tool"
echo "built $out/living ($arch)"
