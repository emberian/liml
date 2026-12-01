#!/bin/sh
# Link the Eval vat: the bootstrapped compiler's REPL (cake.S of the CakeML release; x86-64 only, the
# only target on which CakeML supports Eval), upstream's basis_ffi.c with its `custom` entry renamed
# away, and the machine's multi-vat link behind `custom` (machine/link/evat, Rust).
#   build.sh CAKE_DIR [OUTDIR]    CAKE_DIR holds cake.S, basis_ffi.c, config_enc_str.txt, repl_boot.cml
# Not yet run since the transport moved from evat_ffi.c to Rust: it needs an x86-64 Linux machine
# (OPEN.md O32).  The Rust side is exercised by machine/host/tests/evat.rs.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd_=${1:?directory of the CakeML release}; out=${2:-$here/bin}
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "needs x86-64 Linux, this is $(uname -sm)" >&2; exit 2; }
mkdir -p "$out"
m=$here/../../../machine
CARGO_TARGET_DIR="$m/target" cargo build -q --manifest-path "$m/Cargo.toml" -p g3-link-evat
${CC:-cc} -O2 -DEVAL -Dfficustom=basis_fficustom_unused -c "$cd_/basis_ffi.c" -o "$out/basis_ffi.o"
${CC:-cc} -DEVAL "$cd_/cake.S" "$out/basis_ffi.o" "$m/target/debug/libg3_evat.a" -o "$out/evat-cake" -lm -lpthread -ldl
cp "$cd_/config_enc_str.txt" "$cd_/repl_boot.cml" "$here/vat_boot.cml" "$out/"
cat > "$out/evat" <<EOS
#!/bin/sh
# a vat: the REPL started on vat_boot.cml, in the directory holding its start-up files
cd "$out" && exec ./evat-cake --repl < vat_boot.cml
EOS
chmod +x "$out/evat"
echo "built $out/evat (cake.S $(sha256sum "$cd_/cake.S" | cut -c1-16))"
