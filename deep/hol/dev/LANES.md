# Working rules for `deep/`

All work is in the one shared checkout on `main`; the project-wide rules (bus, commits, build boxes, stopping
processes, disk) are in the owner's FLOW note and apply here unchanged. This file only adds how `deep/hol` is built.

## Building

Theories are built on a build box against the shared read-only toolchain (HOL4 `a9846ebe`, CakeML `ed31510b`,
built through `backend_itreeProof`, `compiler/proofs`, the x64/arm8 config proofs and `cv_translator`). Never run
Holmake inside the shared toolchain tree. Our build tree on the box is `$LIML_TREE/work/deep/hol/<dir>`
(`LIML_TREE` defaults to `lanes/liml-deep2` under the build user's home); set `LIML_BOX` to the build host.
Edit in the checkout, then from `deep/hol`:

- `dev/hm.sh <dir> [Holmake args]`: rsync `deep/hol/<dir>` to the box and run Holmake there, detached, under
  `swarm-build` with a 24G cap (PID file `run/<dir>.pid`, log `logs/hm-<dir>.log` in the tree). It waits about nine
  minutes and prints the tail; `dev/hmtail.sh <dir>` looks again.
- `dev/ihol.sh <dir> <Script.sml> <line> <tacfile>`: loads the script's ancestors and its first `<line>-1` lines,
  then runs the tactic file and prints what follows. Develop proofs with this, one goal at a time; keep tactic
  files in your own scratch directory.
- A new directory needs a `Holmakefile` with `INCLUDES` (see `t1/Holmakefile`). Siblings are `../base` etc.;
  upstream is `$(CAKEMLDIR)/...`.
- One writer per directory at a time (say so on the bus). `INCLUDES` of a sibling is fine once it is built.

## The bar

No `cheat`. A statement that is not proved is a `*_goal_def` definition or a visible hypothesis, never a weakened
theorem under the same name. State each theorem before proving it and check it is not definitional or a textbook
fact under a new name. If a target statement is false, find the counterexample, say so, and prove the true one.
The root `OPEN.md` is the ledger: a change counts only if it closes or narrows an item there.
