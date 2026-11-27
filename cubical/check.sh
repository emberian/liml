#!/bin/sh
# Run with Agda 2.8.0 and the cubical v0.9 source tree (or its registered library).
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
compiler=${AGDA:-agda}
case ${CUBICAL_DIR:-} in
    '') set -- --no-default-libraries --library=cubical-0.9 ;;
    *)  library=$(CDPATH= cd -- "$CUBICAL_DIR" && pwd)/cubical.agda-lib
        test -f "$library"
        registry=$(mktemp "${TMPDIR:-/tmp}/resident-cubical.XXXXXX")
        trap 'rm -f "$registry"' EXIT
        printf '%s\n' "$library" > "$registry"
        set -- --no-default-libraries --library-file="$registry" --library=cubical-0.9 ;;
esac
# Resident declares --safe, --cubical and --guardedness in the source.
# Agda enforces safe imports transitively; preserve the library’s own flags.
"$compiler" "$@" -i "$here" "$here/Resident.agda"
