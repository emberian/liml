#!/bin/sh
# Link a compiled CakeML program against the machine.
#   link.sh PERSONALITY PROGRAM.S OUT     PERSONALITY: vat | display | ws | board | machine
#   link.sh tools OUTDIR                  board_tool, living_tool and g3 into OUTDIR
# The program's machine code is the assembly an in-logic compilation printed; everything else in
# the binary is the Rust of this directory (design/MACHINE.md). Needs cargo and a C compiler
# driver for the assembler and linker. Build output goes to machine/target and nowhere else.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export CARGO_TARGET_DIR="$here/target"
what=$1
if [ "$what" = tools ]; then
  out=$2; mkdir -p "$out"
  cargo build -q --manifest-path "$here/Cargo.toml" -p g3-tools
  for t in board_tool living_tool g3; do cp "$here/target/debug/$t" "$out/$t"; done
  exit 0
fi
asm=$2; out=$3
cargo build -q --manifest-path "$here/Cargo.toml" -p "g3-link-$what"
case "$(uname -s)" in
  Darwin) libs="" ;;
  *)      libs="-lpthread -ldl -lm" ;;
esac
if [ -f "$here/link/$what/native-libs" ]; then libs="$libs $(cat "$here/link/$what/native-libs.$(uname -s)" 2>/dev/null || true)"; fi
${CC:-cc} "$asm" "$here/target/debug/libg3_$what.a" $libs -o "$out" 2>&1 | grep -v 'GNU-stack\|deprecated' || true
test -x "$out"
