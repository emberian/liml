#!/bin/sh
# Link the Eval vat: the bootstrapped compiler's REPL (cake.S of the CakeML release; x86-64 only, the
# only target on which CakeML supports Eval), upstream's basis_ffi.c with its `custom` entry renamed
# away, and evat_ffi.c (the board transport behind `custom`).
#   build.sh CAKE_DIR [OUTDIR]    CAKE_DIR holds cake.S, basis_ffi.c, config_enc_str.txt, repl_boot.cml
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd_=${1:?directory of the CakeML release}; out=${2:-$here/bin}
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "needs x86-64 Linux, this is $(uname -sm)" >&2; exit 2; }
mkdir -p "$out"
${CC:-cc} -O2 -DEVAL -Dfficustom=basis_fficustom_unused -c "$cd_/basis_ffi.c" -o "$out/basis_ffi.o"
${CC:-cc} -O2 -I"$here/../../screenshot/board" -c "$here/evat_ffi.c" -o "$out/evat_ffi.o"
${CC:-cc} -DEVAL "$cd_/cake.S" "$out/basis_ffi.o" "$out/evat_ffi.o" -o "$out/evat-cake" -lm
cp "$cd_/config_enc_str.txt" "$cd_/repl_boot.cml" "$here/vat_boot.cml" "$out/"
cat > "$out/evat" <<EOS
#!/bin/sh
# a vat: the REPL started on vat_boot.cml, in the directory holding its start-up files
cd "$out" && exec ./evat-cake --repl < vat_boot.cml
EOS
chmod +x "$out/evat"
echo "built $out/evat (cake.S $(sha256sum "$cd_/cake.S" | cut -c1-16))"
