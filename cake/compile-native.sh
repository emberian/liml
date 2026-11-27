#!/bin/sh
# Compile the extracted kernel together with its small command-line adapter.
set -eu

usage() {
    echo 'Usage: compile-native.sh --bootstrap TOOLCHAIN_DIRECTORY' >&2
    echo '       CAKE_DIR=TOOLCHAIN_DIRECTORY compile-native.sh KERNEL.sexp DRIVER.cml EXECUTABLE' >&2
    echo '       CAKE_DIR=TOOLCHAIN_DIRECTORY compile-native.sh --assembly arm8|x64 KERNEL.sexp DRIVER.cml OUTPUT.S' >&2
    exit 2
}

case "$(uname -m)" in
    arm64|aarch64)
        arch=arm8
        digest=ddd3a2520adc1918068e31cc8080610cada82e1ce6e3227cb7e1900f7c41dd36
        ;;
    x86_64|amd64)
        arch=x64
        digest=f5f87a86e684403ba24a5a626ec357dd99efe9cd10bac08a2fc02614039ae4cd
        ;;
    *) echo "Unsupported native architecture: $(uname -m)" >&2; exit 2 ;;
esac

# Compile the FFI separately so musl sees the timeval declaration and the
# assembler only receives its own source. Both bootstrap and worker use it.
link_native() {
    "${CC:-cc}" -O2 -include sys/time.h -c "$2" -o "$tmp/ffi.o"
    "${CC:-cc}" "$1" "$tmp/ffi.o" -lm -o "$3"
}

if [ "${1:-}" = --bootstrap ]; then
    [ "$#" -eq 2 ] || usage
    dest=$2
    if [ -e "$dest" ]; then
        echo "Toolchain destination already exists: $dest" >&2
        exit 2
    fi
    parent=$(dirname "$dest")
    mkdir -p "$parent"
    tmp=$(mktemp -d "$parent/cake-bootstrap.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    url="https://github.com/CakeML/cakeml/releases/download/v3400/cake-$arch-64.tar.gz"
    curl --fail --location --silent --show-error "$url" -o "$tmp/compiler.tar.gz"
    if command -v sha256sum >/dev/null 2>&1; then
        actual=$(sha256sum "$tmp/compiler.tar.gz" | awk '{print $1}')
    else
        actual=$(shasum -a 256 "$tmp/compiler.tar.gz" | awk '{print $1}')
    fi
    [ "$actual" = "$digest" ] || { echo 'Unexpected CakeML archive digest' >&2; exit 1; }
    tar -xzf "$tmp/compiler.tar.gz" -C "$tmp"
    release="$tmp/cake-$arch-64"
    link_native "$release/cake.S" "$release/basis_ffi.c" "$release/cake"
    mv "$release" "$dest"
    exit 0
fi

assembly=false
if [ "${1:-}" = --assembly ]; then
    [ "$#" -eq 5 ] || usage
    arch=$2
    case "$arch" in arm8|x64) ;; *) usage ;; esac
    assembly=true
    shift 2
fi
[ "$#" -eq 3 ] || usage
: "${CAKE_DIR:?Set CAKE_DIR to a built CakeML release directory}"
kernel=$1
driver=$2
output=$3
mkdir -p "$(dirname "$output")"
tmp=$(mktemp -d "$(dirname "$output")/cake-build.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
# --print_sexp writes to stderr. At this point only the adapter is parsed,
# so its references to the translated kernel and standard library are unbound.
if ! "$CAKE_DIR/cake" --print_sexp --exclude_prelude=true --skip_type_inference=true \
        < "$driver" > /dev/null 2> "$tmp/driver.sexp"; then
    cat "$tmp/driver.sexp" >&2
    exit 1
fi
python3 - "$kernel" "$tmp/driver.sexp" > "$tmp/worker.sexp" <<'PY'
import sys
from pathlib import Path


def declarations(path):
    source = Path(path).read_bytes().strip()
    if not (source.startswith(b"(") and source.endswith(b")")):
        raise SystemExit(f"Expected a CakeML declaration list in {path}")
    return source[1:-1]


sys.stdout.buffer.write(b"(\n" + b"\n".join(map(declarations, sys.argv[1:])) + b"\n)\n")
PY
# The compiler checks the combined kernel and driver against its basis.
"$CAKE_DIR/cake" --target="$arch" --sexp=true < "$tmp/worker.sexp" > "$tmp/worker.S"
if [ "$assembly" = true ]; then
    mv "$tmp/worker.S" "$output"
    exit 0
fi
link_native "$tmp/worker.S" "$CAKE_DIR/basis_ffi.c" "$tmp/worker"
mv "$tmp/worker" "$output"
