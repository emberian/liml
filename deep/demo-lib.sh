# Shared by the demos under deep/: run a command on a "machine" that is either an ssh host or,
# when the host is the word `local`, a directory on this machine.  Sourced, not run.
#   on HOST DIR CMD...        run CMD in DIR on HOST
#   put FILE HOST DIR NAME    copy a local file to DIR/NAME on HOST
#   get HOST DIR NAME FILE    copy DIR/NAME on HOST to a local file
#   ship HOST DIR PATH...     make DIR/repo on HOST hold machine/ (the Rust) and the given paths of this
#                             repository at their places (a remote host needs cargo and a C compiler driver)
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
on() { local h=$1 d=$2; shift 2; if [ "$h" = local ]; then (mkdir -p "$d" && cd "$d" && sh -c "$*"); else ssh "$h" "mkdir -p $d && cd $d && $*"; fi; }
put() { if [ "$2" = local ]; then mkdir -p "$3" && cp "$1" "$3/$4"; else scp -q "$1" "$2:$3/$4"; fi; }
get() { if [ "$1" = local ]; then cp "$2/$3" "$4"; else scp -q "$1:$2/$3" "$4"; fi; }
ship() {
  local h=$1 d=$2 p; shift 2
  if [ "$h" = local ]; then mkdir -p "$d"; rm -f "$d/repo"; ln -s "$repo" "$d/repo"; return; fi
  ssh "$h" "mkdir -p $d/repo"
  rsync -a --exclude target "$repo/machine" "$h:$d/repo/"
  for p in "$@"; do ssh "$h" "mkdir -p $d/repo/$(dirname "$p")"; rsync -a --exclude bin --exclude runs "$repo/$p" "$h:$d/repo/$(dirname "$p")/"; done
}
