#!/bin/sh
# Link the image: the bootstrapped compiler's assembly (cake.S), the unchanged upstream basis_ffi.c,
# and the record/replay layer between them.  x86-64 Linux only (upstream supports Eval there).
#   build.sh CAKE_S [OUTDIR]
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cake_s=${1:?path of cake.S}; out=${2:-.}
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "needs x86-64 Linux, this is $(uname -sm)" >&2; exit 2; }
mkdir -p "$out"
${CC:-cc} -O2 -DEVAL -include "$here/basis_rename.h" -c "$here/basis_ffi.c" -o "$out/basis_ffi.o"
${CC:-cc} -O2 -Wall -c "$here/replay_ffi.c" -o "$out/replay_ffi.o"
${CC:-cc} -DEVAL "$cake_s" "$out/basis_ffi.o" "$out/replay_ffi.o" -o "$out/cake" -lm
echo "built $out/cake from cake.S $(sha256sum "$cake_s" | cut -c1-16)…"
