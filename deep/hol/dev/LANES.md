# Working rules for agents on `deep/` (read before touching anything)

Repo worktree (Mac): `/Users/ember/dev/liml-wt-deep`, branch `deep/resume-by-replay`. Everything lives under `deep/`.
Never touch `main`, another worktree, `/Users/ember/Documents/Codex/`, or `/home/hbox/lanes/liml-deep` on hbox
(the shared, read-only toolchain: HOL4 `a9846ebe` at `/home/hbox/lanes/liml-deep/HOL`, CakeML `ed31510b` at
`/home/hbox/lanes/liml-deep/cakeml`, both built through `backend_itreeProof`, `compiler/proofs`, the x64/arm8
config proofs and `cv_translator`). Another agent reads that tree; do not run Holmake inside it.

## Building

Our build tree on hbox is `/home/hbox/lanes/liml-deep2/work/deep/hol/<dir>` (a copy of the predecessor's built
theories `base vat node t1 compile eval`, plus new directories). Edit on the Mac, then from `deep/hol`:

- `dev/hm.sh <dir> [Holmake args]`: rsync `deep/hol/<dir>` to hbox and run Holmake there detached under
  `swarm-build` (24G cap), PID file `~/lanes/liml-deep2/run/<dir>.pid`, log `~/lanes/liml-deep2/logs/hm-<dir>.log`.
  It waits about nine minutes and prints the tail; `dev/hmtail.sh <dir>` looks again.
- `dev/ihol.sh <dir> <Script.sml> <line> <tacfile>`: interactive check. Loads the script's ancestors and its
  first `<line>-1` lines, then runs the tactic file (start it with `g '...'; e (...)` or `Theorem`-free ML) and
  prints the output after the mark. Use this to develop a proof step by step; do not rebuild a whole theory to
  see one goal. Put tactic files in your own scratch directory, not in the repo.
- A new directory needs a `Holmakefile` with `INCLUDES` (see `deep/hol/t1/Holmakefile`). Sibling directories are
  `../base` etc.; upstream is `$(CAKEMLDIR)/...`.
- One agent per directory. Do not edit or build another agent's directory; `INCLUDES` of a sibling is fine once
  it is built (Holmake will rebuild a sibling only if its sources changed, so do not sync changes into it).
- hbox `/tmp` is a RAM disk: write nothing large there. Nothing heavy on the Mac. No unfiltered test suites.
- Disk pressure is a stop condition: stop writing, measure, report. Delete only what you created.

## Stopping processes: PID file or nothing (incident 2026-10-10)

A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **A process you started is stopped by the PID in its PID file**, and only that. Every detached job
  writes one (`nohup ... & echo $! > job.pid`). No PID file, no kill: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.

## Git

Commit often, named files only (`git add <file>...`; never `git add -A`, never `git stash`), message via
`git commit -F <file>`, trailer `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`, then `git push`.
If signing is refused use `git -c commit.gpgsign=false commit`. Other agents commit to the same branch: `git pull
--rebase` before pushing if the push is rejected. Do not edit `deep/OPEN.md` (the lead keeps it); report instead.

## The bar

No `cheat`. A statement you could not prove is a `*_goal_def` definition or a clearly marked hypothesis, never a
weakened theorem under the same name. State each theorem before proving it and check it is not definitional or a
textbook fact under a new name. If a target statement is false, find the counterexample, say so, and prove the
true one. A PreToolUse hook sometimes refuses a call with "cv could not verify this hook frame": retry it.
