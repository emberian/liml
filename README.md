trying to explore the idea of "why did the computer die when you took a screenshot of it and why isn't there a way to not do that"

# Live Image ML

Live Image ML (LIML) is an attempt to build a computer in which a running program, or an interface made of
several programs, can be saved, sent to another machine, opened there and continued, with a machine-checked
theorem that the continuation is the one the original would have had. It is built from HOL4 (the prover),
CakeML (a verified ML compiler) and Candle (a verified HOL Light), for a cluster of machines that trust each
other: no cryptography. The aim is a system like a Lisp machine, where the running image is the thing you
work in, but distributed and proved.

It is far from that. Today there is one kind of program, a *vat*: a CakeML program that journals every input
record before acting on it, with a resident written as a pure HOL function. The main thing that runs is a
terminal interface of seven vats, one process each: a compositor and residents (a clock, counters, a feed, a
text field, a switch) that keep acting on their own, routed by the state worker's permission board. It can be
captured while it runs and someone is clicking, restored live on another machine and used there, with a
theorem that the capture is a state the interface could be in. Any vat can be killed and continued on another
machine and instruction set from its journal, and a vat's code can be replaced while a request to it is
pending, with theorems from the HOL function down to the machine code. Around them is a large body of code and proofs from an unsupervised first run, most of which
says little. This page says which is which.

- [AMBITION.md](AMBITION.md): what the machine is for, idea by idea, and how far each is.
- [OPEN.md](OPEN.md): the one ordered list of hard things left, and who is on each.
- [LEDGER.md](LEDGER.md): what the first run's theorems say with the project's names removed.
- [docs/HISTORY-first-run.md](docs/HISTORY-first-run.md): the audit of the first run (27 to 28 November
  2026: about 2,080 commits and 310,000 lines), with the worker and opcode tables.

## What you can do with it today

Only things that have been run are listed. The display, the board, the first vat and the state worker are
linked from assembly that the verified compiler produced inside the logic and that is checked in, so
building one needs a C compiler and nothing else, on arm64 or x86-64, Linux or macOS. The two REPL demos
(`deep/vat-eval`, `deep/living/eval`) and the first-run workers use a release compiler binary instead.

**Use a living interface, capture it while it runs, and continue it elsewhere.** In a terminal of at least
80x24 with mouse reporting:

```sh
cd deep/living && ./build.sh && ./living.sh fresh /tmp/ld && ./living.sh front /tmp/ld
```

The clock and the feed move by themselves. Click the pad to count, click the feed to raise its step, type
into the field, click `[ rewire the pad ]` to give the pad to the other counter, `ctrl-R` / `ctrl-G` to revoke
and grant. `ctrl-\` captures while everything keeps running (markers, no stop); `living.sh pack`, `unpack`,
`restore` and `start` continue the capture on another machine, where the messages that were in flight at the
cut are delivered and the interface takes your clicks; `restore` without `start` is the frozen picture.
`ctrl-Q` leaves the front; `./living.sh stop /tmp/ld` stops the vats by their PID files. `./demo.sh` does all
of it without a person, with a tooth (the same running system copied without markers gives a capture in which
messages were consumed that were never sent). Details: [deep/living/README.md](deep/living/README.md).

**Use the single-process display, kill it, and continue it elsewhere.** In a terminal of at least 80x24
with mouse reporting:

```sh
cd deep/display && ./build.sh && ./display
```

Click the blue pad to count; click `[ rewire the pad ]` and the same cells belong to another resident; type
into the `type>` field; right-drag a surface to move and raise it (the `note` has a hole you can click
through); `ctrl-R` revokes the focused surface's resident, `ctrl-G` grants again, `ctrl-C` quits. Kill it any
way you like and start it again, here or on another machine with `display.journal` copied over: the screen,
the wiring, the counts and the text come back and the next click continues. `./demo.sh` does this without a
person, with a control and a tooth (one changed journal byte changes the screen); `DEMO_REMOTE=<host>` puts
the second half on another machine. Details: [deep/display/README.md](deep/display/README.md).

**Capture a running three-vat interface and restore it on another machine.**
[deep/screenshot/board/DEMO.md](deep/screenshot/board/DEMO.md): three processes of one binary (two sources
and a panel) talk through spool files; the capture is taken with messages in flight, restored live on a
second machine and on arm64, and a frozen restore is shown beside it. Controls: no deduplication, an
inconsistent cut and a flipped journal byte each give a different result. Needs two hosts reachable by `ssh`
(`BOARD_A`, `BOARD_B` and their directories).

**Change a resident's code inside its running process.** [deep/living/eval/README.md](deep/living/eval/README.md):
vat 3 of the living display runs as CakeML's REPL; source sent to it while someone clicks is compiled in
that process with `Eval` and becomes the counter's turn (it counts by twos, a new button appears); a capture
restored on another machine compiles the same source again from the journal and continues. x86-64 only;
the bytes that run are the CakeML release's, not named by any theorem (O31), and nothing new is proved about
this vat.

**Replace a running vat's binary** (not a change to a living image). [deep/upgrade/README.md](deep/upgrade/README.md):
the process is stopped and a binary compiled ahead, carrying old and new code, is started on the same
journal; a counter waiting on a keeper's reply and the keeper are replaced this way, with two teeth.

**Kill a program whose state is a function, and resume it.** [deep/vat/DEMO.md](deep/vat/DEMO.md): the
first vat, whose resident's state is a CakeML closure built up from its inputs, killed with `kill -9` after
four inputs and resumed on a second x86-64 box and on arm64 from a 256-byte journal. Needs `VAT_A`, `VAT_B`
and `VAT_SCRATCH`.

**Kill the CakeML REPL mid-declaration and resume it.** [deep/vat-eval/DEMO.md](deep/vat-eval/DEMO.md):
`cake --repl`, a program that compiles and installs code while it runs, resumed on a second x86-64 machine
from its foreign-call replies alone. It runs the release compiler binary, so no theorem here names its bytes
([OPEN.md](OPEN.md), O31).

**The state worker under the Python dataflow graph.** The worker is a vat; Python schedules the graph and
computes the node functions ([worker/TRUST-PYTHON.md](worker/TRUST-PYTHON.md)). Needs Python 3.10 or later.

```sh
python3 examples/reactive_view.py         # a small reactive display over the worker
python3 examples/membrane_interaction.py
python3 tests/always_accept.py            # the same two against a worker that accepts everything:
                                          # both outputs change, so the proved checks matter
```

**The first-run prototype.** Python scenarios over eleven stateless CakeML functions (`make demo`, `make
grow`, `make handoff`; `make witness`, `make transport` and `make escrow` need a Candle binary). They are
scenarios: each script writes its own programs and inputs. For at least 35 of the 93 examples, a worker that
accepted everything would print the same thing; another 38 could not be run where that was measured
([OPEN.md](OPEN.md), O13).

## What is proved

Plain statements. All of it is over upstream CakeML's own semantics (`itree_semantics`, `machine_sem_itree`,
`prune`, the compiler and its correctness theorem); nothing in `deep/` defines a language or a machine of its
own. "Built" means compiled on a build box at the pinned versions with no `cheat`; the builds are reported in
the directories' own documents and on the project's message bus, and no build log for `deep/` or `worker/` is
committed yet ([OPEN.md](OPEN.md), O14).

**One vat** (`deep/hol/host`, `deep/hol/node`, `deep/hol/safe`). Built.

- *Any translated function is a journalling vat* (`host_prog_host_tree`). For any pure HOL function `turn :
  state -> record -> state # messages` that CakeML's translator accepts, the program `host_prog` (the
  translated declarations, a journalling shim of four foreign calls, and an event loop) has the interaction
  tree of a vat whose resident is `turn`: every live input is written to the journal before the program acts
  on it, a turn's messages are emitted before the next record is asked for, and on any journal it emits
  `turn` folded over the journal (`host_prog_mrun`).
- *A crashing node refines one run* (`crash_refinement`): however often a vat crashes and restarts from its
  journal, each incarnation's outputs are outputs of the one sequential run on that journal. This is about the
  source program's tree; the node on the machine's tree is not yet stated (O19).
- *It never reaches a type error* (`infers_safe_itree`): a program that the type inferencer, evaluated in the
  logic, accepts has `safe_itree`. Applied to every vat in the tree.
- *Resume across instruction sets* (`vat_x64_arm8_resume`, `display_arm8_x64_resume`,
  `ws_vat_x64_arm8_resume`): stop the machine code on one architecture after any run, start the other
  architecture's machine code on the journal, and it either runs out of memory or pauses in a state whose
  remaining behaviour is the same source residual. The only hypotheses are the machine configurations and
  that the loader put the proved bytes in memory (`installed`). The relation between a live run and its replay
  is derived from the journal (`vrep_sound`, `vrep_total`), not assumed. The resumed machine emits the replayed
  turns' outputs again (O22).
- *Resume by replay with `Eval`* (`resume_by_replay_eval`, `deep/hol/evalc`): the same for programs that
  compile and run code at run time, over an interaction tree for `Eval` programs read off the big-step
  semantics (`itree_of_sem_spec`), which agrees with upstream's tree when there is no `Eval`. Upstream's
  interaction-tree compiler theorem assumes no `Eval`; this lifts it.
- *When running out of memory is excluded* (`resume_by_replay_exact`, `deep/hol/space`): if the program is
  safe for space at the machine's limits, there is no out-of-memory leaf. No resident in the tree is yet shown
  safe for space, and "B needs no more than A did" is false as a consequence of the compiler theorem (O19).

**The display** (`deep/hol/display`, `displayProg`, `displayc`). Built. After any journal, the frame the
display holds is the painter's composition of its scene, and incremental redraw equals full redraw; a press
is delivered to a resident exactly when that resident is the unrevoked peer of the surface visible at that
cell; an update from before a rewire is refused for ever; a revoked resident is sent nothing and not stepped
(`compose_visible`, `redraw_compose`, `press_reaches_visible`, `rewired_route_never_reappears`,
`revoked_stays_silent`). `display_vat_frame` ties these to the interaction tree of the compiled program. The
painter's-algorithm facts are textbook alone; they carry weight because the frame they describe is the one
the program holds and hit-tests against. In the living interface (`deep/hol/living`) the residents are separate vats, and
the compositor's routing board is a state of the state worker changed only by its step function
(`living_board_is_worker`), so the worker's epoch and revocation theorems are about the display that runs
(`living_rewired_refused_run`, `living_revoked_refused`, `living_press`, `living_frame`).

**The state worker** (`hol/liveStateScript.sml`, `deep/hol/wstate`, `wstatec`; table in
[worker/README.md](worker/README.md)). Built. Any sequence of requests computes the fold of the HOL step
functions (`ws_threading`); a replaced route never delivers again, a revoked provider stays silent, a revoked
permission does not come back, a write needs a grant that was made, after any later requests (`wire_*`); the
worker's own snapshot request restores exactly the abstract state, and revocations survive it
(`ws_resume_exact`, `wire_revocation_survives_resume`). As a vat: however a sender cuts its requests into
records, the vat emits exactly the replies of the step function (`ws_vat_serves`), and the installed x64 and
arm8 machine code does that or stops early for lack of memory (`ws_vat_x64_serves`, `ws_vat_arm8_serves`).

**Several vats** (`deep/screenshot`; statements in
[deep/screenshot/README.md](deep/screenshot/README.md)). Built.

- *The specification machine* (`vatSys`): vats indexed by a byte, every emit a message addressed by its first
  byte, delivery exactly once in any order. Every reachable state is a replay of its logs, and steps of
  different vats commute.
- *The cluster refines it* (`cluster_refines`, `cluster_step`, `cluster_complete`): nodes with durable
  journals that crash at any step, and a spool transport that drops a repeated emit and delivers in any
  order, have exactly the runs of the specification machine.
- *Cuts* (`cut_reachable`, `cut_inconsistent`, instantiated for the running board as `board_live_restore`): a
  capture of journals and spools that is a consistent cut of a run restores to a state the system can reach,
  from which the actual state is reachable; an inconsistent one restores to no state it could be in. With the
  names removed, the first is the Chandy-Lamport theorem; it is stated over upstream's trees, so it holds of
  every vat in this tree.
- *A cut taken while the vats run* (`marker_copy`, `living_capture`): every vat of the living interface
  stamps each message with the highest capture colour it has consumed (proved of the compiled program,
  `living_painted`), and the cut by colours, computed from copies of the journals and spools made one file at
  a time while the vats keep running, is local and consistent, so its live restore is a state the interface
  can reach. With the names removed the cut by colours is Lai and Yang's; the copy theorem and its discharge
  for the compiled program are the new part. The cut is computed from the files by trusted Rust
  (`machine/tools`, `living_tool`) to the HOL definition.
- *What a screenshot must hold* (`same_pixels_different_click`, `logs_determine`, and four counterexamples in
  `vatWitness`): two states of the running board show the same pixels, everything ever shown being equal, and
  the same next click goes to different vats; the journals as ordered lists, not the picture and not the set
  of consumed messages, determine what happens next.

**Replacing a vat's binary** (`deep/hol/upgrade`, `upgradeProg`, `upgradec`; a restart with code compiled
ahead, not a change inside a running image). Built. On every journal without an upgrade record, the compiled new binary of the counter (and of the keeper) emits exactly what the old one
emits, in corresponding states (`counter_binaries_agree`, about `itree_semantics` of both programs), so the
binary can be swapped at any point; after an upgrade record the state is the migrated state fed the kept and
later records (`counter_upgrade_run`). That the new code agrees with the old on a pending request exactly for
the old reply constructors is proved for this counter only, at the level of its HOL functions
(`counter_obligation`; O11).

**From the first run**, the results that survive reading ([LEDGER.md](LEDGER.md) grades 71 statements: 12
real, 13 routine, 19 textbook, 15 by definition, 12 toy): a first-order calculus (numbers, addition, `let`,
types that name a row of a fact table; no functions) with exact type inference, the theorem that a checked
term evaluates to a listed fact, and preservation and progress, whose checker and evaluator run in a worker;
termination of the simply typed language one worker interprets (it still runs on fuel); two small compiler
results and one adequacy theorem over every input of one opcode; and, in Agda and in no worker,
normalization by evaluation for the simply typed lambda calculus and typing of normal forms in a small
dependent system.

Not true, whatever older text says: that there is a dependent source language (the Agda "syntax" indexes
each term by its own meaning); that Candle checks any theorem of this tree; that anything forks, merges or
saves a heap; that membranes are verified.

## What is trusted

- The HOL4 kernel and Poly/ML; the definitions of CakeML's semantics and of the x64 and ARMv8 machine
  models.
- That the assembler, linker and loader put the proved bytes in memory as the compiler theorem assumes
  (`installed`), that the `.S` files in the tree are the bytes of the compile theorems, and that the hardware
  is the modelled instruction set.
- The machine (`machine/`, Rust; manual and contracts in [design/MACHINE.md](design/MACHINE.md)), which moves
  bytes and decides nothing: the four-call vat link every compiled program here links against (journals, the
  spool, deduplication by sender and index; it is the cluster model's transport by reading and by test, not by
  proof), the terminal front and the capture's cut (`living_tool`), and the devices. The C it replaced is in
  `attic/c`. Its storage contracts are tested against reference models under kills, loss of power and a full
  disk (MACHINE.md section 16); the terminal implementing three escape sequences as modelled is not. The
  operating system under all of it.
- Out of memory: any machine may stop at any point. Nothing bounds it for a resident that runs.
- Every machine in the cluster. There is no defence against a dishonest one, and an edited journal or
  snapshot chooses the state it installs.

## What is Python and unverified

All of `runtime/`, `calculus/`, `cluster/`, `candle/` and `examples/`: about 24,000 lines in `runtime/`
alone. That includes everything called a membrane, a journal, custody or a store outside the state worker;
the scheduling and node functions of the dataflow graph; the "cluster", which is one process that
serializes requests; and the choice of what to ask each worker. The rule from here on is that new Python is
transport only, and anything that decides something is HOL and CakeML.

## Map of the tree

| Path | Contents |
|---|---|
| `deep/` | The machine being built: the one vat, resume, `Eval`, the display, the worker as a vat, and several vats (`deep/screenshot/`). Start at [deep/README.md](deep/README.md). |
| `worker/` | The state worker: what is proved and trusted. [worker/README.md](worker/README.md). |
| `hol/`, `cake/` | First-run HOL4 theories that some worker depends on ([ROOTS](ROOTS)), the worker sources, bundled assembly and link scripts. `hol/liveStateScript.sml` is the state worker's model. |
| `cubical/` | First-run Cubical Agda reachable from `cubical/Resident.agda`, including the 103 modules that Python has the Agda checker evaluate at run time for three examples. Nothing is compiled from it. |
| `attic/` | First-run theories and modules nothing depends on, moved unedited. |
| `runtime/`, `calculus/`, `cluster/`, `candle/`, `examples/`, `tests/` | Python. |
| `notes/` | The first run's topic documents, in its vocabulary, unaudited. Where they disagree with this page or the ledger, they are wrong. |
| `scripts/`, `records/` | Gates (`make static-gates`) and records of builds and of the accept-everything run. |

## Building

Proofs are built on a build box, not on a laptop. Pins: HOL4
`a9846ebe221d7c6617188a6bf66f30d5d8136b84`, CakeML `ed31510b3b0d0523283b68ef7066882526d77df9`; for the
first-run Agda, Agda 2.8.0 and the cubical library v0.9. CakeML's backend proofs take hours and tens of
gigabytes from cold, so keep one built toolchain read-only and build this tree beside it under a memory
cap, with `Holmake --no_prereqs` so that nothing is rebuilt inside the toolchain.

- `deep/`: set `HOLDIR` and `CAKEMLDIR` and run `Holmake --no_prereqs` in a `deep/hol/<dir>` or
  `deep/screenshot/hol/<dir>`. `deep/hol/dev/hm.sh <dir>` syncs one directory to the host named by
  `LIML_BOX` and builds it there detached, with a PID file and a log; see
  [deep/hol/dev/LANES.md](deep/hol/dev/LANES.md). The in-logic compilations (`compile`, `displayc`,
  `wstatec`, `screenshot/hol/boardc`) write the `.S` files that the demos link.
- `worker/` and `hol/liveStateScript.sml`: see [worker/README.md](worker/README.md).
- First-run trees: `make proof` (`hol/`), `make translation` (`cake/`), `make cubical`; what failed is in
  [records/BUILD.md](records/BUILD.md).
- `make static-gates` takes seconds and needs no prover: every live theory is reachable from a root, no
  new term datatype has appeared, links resolve and [OPEN.md](OPEN.md) parses.

A passing build means the proofs check. It does not mean a statement says anything. Before proving a
theorem, write it down and ask: with the names removed, is it a textbook fact; does it hold by unfolding a
definition; is it about code that runs; would replacing the proved check by "accept" change a
demonstration.

## Where it is going

In order ([OPEN.md](OPEN.md) has the full list and the owners): forks of the living interface whose
outputs to the world are held back until one is chosen (proved for the specification machine, not yet run);
the upgrade obligation for every resident, not one counter; saving a heap instead of replaying journals; one
typed language with requests, compiled to the vat; the pinned `Eval` image under its theorem, then residents
installed at run time and Candle in a vat; outputs exactly once; replies checked against a type; theorems as
values passed between vats.
