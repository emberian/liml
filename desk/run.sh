#!/bin/sh
# The living desktop, in a window.  One command:
#
#     desk/run.sh [DIR]
#
# DIR is the machine's directory (journals, spools, store; default res/build/desk-machine).  The
# first time, the residents of desk/res are type-checked by the Res checker and sent to vat 0 as
# its Install; after that the machine resumes from its journals, so running this again after a
# quit, a crash or a kill -9 continues where it was.  `desk/run.sh DIR new` starts DIR afresh.
#
# What runs: res/build/res (the resident language machine, derived from res/hol and desk/hol and
# compiled by the CakeML release compiler) linked with machine/ (the hardware, Rust), one process
# per vat under the launcher `g3 run`.  Nothing here is Python.  Close the window to stop.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$here/..
dir=${1:-$root/res/build/desk-machine}
export CARGO_TARGET_DIR="$root/machine/target"
# RES_BUILD names a directory holding prebuilt `res` and `resboot` (used while res/hol is mid-edit)
if [ -z "${RES_BUILD:-}" ]; then
  make -s -C "$root/res" build/res build/resboot
  RES_BUILD=$root/res/build
fi
cargo build -q --manifest-path "$root/machine/Cargo.toml" -p g3-tools
g3=$CARGO_TARGET_DIR/debug/g3
if [ "${2:-}" = new ]; then
  [ -f "$dir/pid/launcher.pid" ] && { echo "a launcher may be running on $dir (pid file present): stop it first" >&2; exit 1; }
  rm -rf "$dir/j" "$dir/out" "$dir/pid" "$dir/view" "$dir/gone" "$dir/stop"
fi
mkdir -p "$dir/pid"
rm -f "$dir/stop"
if [ ! -f "$dir/j/0.g3j" ] && [ ! -f "$dir/out/w.g3s" ]; then
  src="$here/res/toolbox.res $here/res/living.res $here/res/notes.res $here/res/desk.res"
  "$RES_BUILD/resboot" check desk $src
  "$RES_BUILD/resboot" frame desk 0,1,3,4,5 $src > "$dir/install.bin"
  "$g3" winject "$dir" 0 --file "$dir/install.bin" >/dev/null
fi
echo $$ > "$dir/pid/launcher.pid"
trap 'rm -f "$dir/pid/launcher.pid"' EXIT
G3_NET=${G3_NET:-off} "$g3" run "$dir" "$RES_BUILD/res"
