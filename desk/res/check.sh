#!/bin/sh
# Type-check desk/res/*.res with the resident language's own checker (res/hol/resCheckScript.sml,
# derived to CakeML and compiled natively: res/build/resboot).  Prints what is refused, under the
# declaration that brings it; exits non-zero if anything is.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
make -s -C "$here/../../res" build/resboot
"$here/../../res/build/resboot" check desk "$here/toolbox.res" "$here/notes.res" "$here/living.res" "$here/desk.res"
