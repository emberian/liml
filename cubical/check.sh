#!/bin/sh
# Run with Agda 2.8.0 and the cubical v0.9 source tree (or its registered library).
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
compiler=${AGDA:-agda}
aggregate=$(mktemp -d "${TMPDIR:-/tmp}/liml-cubical.XXXXXXXX")
trap 'rm -rf "$aggregate"' EXIT
case ${CUBICAL_DIR:-} in
    '') set -- --no-default-libraries --library=cubical-0.9 ;;
    *)  library=$(CDPATH= cd -- "$CUBICAL_DIR" && pwd)/cubical.agda-lib
        test -f "$library"
        registry="$aggregate/libraries"
        printf '%s\n' "$library" > "$registry"
        set -- --no-default-libraries --library-file="$registry" --library=cubical-0.9 ;;
esac
# Resident exposes the public names. Check independent proof modules too.
# Drop Agda's in-memory interfaces between groups. A single aggregate over
# the entire library retains several gigabytes of unrelated normal forms.
count=0
group=0
for source in "$here"/*.agda; do
    [ "$source" != "$here/Resident.agda" ] || continue
    if [ "$count" -eq 0 ]; then
        group=$((group + 1))
        batch="$aggregate/LimlCheck$group.agda"
        printf '{-# OPTIONS --cubical --safe --guardedness #-}\nmodule LimlCheck%s where\n' "$group" > "$batch"
    fi
    module=${source##*/}
    printf 'import %s\n' "${module%.agda}" >> "$batch"
    count=$((count + 1))
    if [ "$count" -eq 8 ]; then
        "$compiler" "$@" -i "$here" -i "$aggregate" "$batch"
        count=0
    fi
done
if [ "$count" -gt 0 ]; then
    "$compiler" "$@" -i "$here" -i "$aggregate" "$batch"
fi
# The facade itself imports the largest transitive closure. Give it a fresh
# process instead of retaining its interfaces alongside another batch.
"$compiler" "$@" -i "$here" "$here/Resident.agda"
