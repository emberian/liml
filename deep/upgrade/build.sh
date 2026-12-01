#!/bin/sh
# Link the five vat binaries and the spool tool for this machine.  Each binary's machine code is the
# checked-in output of the in-logic compilation (deep/hol/upgradec writes <Prog>.<arch>.S); the transport
# is the machine's multi-vat link (machine/, Rust): one process is one vat, a journal per vat, one spool.
#   build.sh [OUTDIR]     (default: ./bin)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
m=$here/../../machine
out=${1:-$here/bin}
case "$(uname -m)" in
  arm64|aarch64) arch=arm8 ;;
  x86_64|amd64)  arch=x64 ;;
  *) echo "unsupported machine $(uname -m)" >&2; exit 2 ;;
esac
mkdir -p "$out"
for p in counter1 counterU counterL keeper1 keeperU; do
  "$m/link.sh" board "$here/$p.$arch.S" "$out/$p"
done
"$m/link.sh" tools "$out"
echo "built counter1 counterU counterL keeper1 keeperU ($arch) and board_tool in $out"
