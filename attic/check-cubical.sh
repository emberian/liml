#!/bin/sh
# Check every attic Agda module against the live tree, one process per module,
# continuing past failures. Same toolchain settings as cubical/check.sh.
set -u
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
compiler=${AGDA:-agda}
case ${CUBICAL_DIR:-} in
    '') set -- --no-default-libraries --library=cubical-0.9 ;;
    *)  registry=$(mktemp "${TMPDIR:-/tmp}/liml-attic.XXXXXXXX")
        trap 'rm -f "$registry"' EXIT
        printf '%s\n' "$(CDPATH= cd -- "$CUBICAL_DIR" && pwd)/cubical.agda-lib" > "$registry"
        set -- --no-default-libraries --library-file="$registry" --library=cubical-0.9 ;;
esac
failed=0
for source in "$here"/cubical/*.agda; do
    "$compiler" "$@" -i "$here/../cubical" -i "$here/cubical" "$source" || { echo "FAILED $source"; failed=1; }
done
exit $failed
