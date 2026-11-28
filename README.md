trying to explore the idea of "why did the computer die when you took a screenshot of it and why isn't there a way to not do that"

# Live Image ML

Live Image ML (LIML) is an attempt to build a computer in which a running program can be saved, sent to
another machine, opened there and continued, with a machine-checked theorem that the continuation is the one
the original would have had. It is built from HOL4 (the prover), CakeML (a verified ML compiler) and Candle
(a verified HOL Light), and it is meant for a cluster of machines that trust each other: no cryptography.
The aim is a system like a Lisp machine, where the running image is the thing you work in, but distributed
and proved.

It is far from that. Today one small program with a function as its state can be killed on one machine and
resumed on two others from a 256-byte journal, with a theorem about why; and one long-lived program that
holds routing and permission state has a theorem from its specification down to its machine code. Around
them is a large body of code and proofs from an unsupervised first run, most of which says little. This
page says which is which.

- [AMBITION.md](AMBITION.md): what the machine is for, idea by idea, and how far each is.
- [OPEN.md](OPEN.md): the ordered list of hard things left, and who is on each.
- [LEDGER.md](LEDGER.md): what the first run's theorems say with the project's names removed.
- [docs/HISTORY-first-run.md](docs/HISTORY-first-run.md): the audit of the first run (27 to 28 November
  2026: about 2,080 commits and 310,000 lines), with the worker and opcode tables.

## What works today

Only things that have been run are listed.

**Kill a program and resume it elsewhere.** `deep/vat/demo.sh` builds the vat program on two Linux build
boxes and on the machine it is started from, runs it on the first box, kills it with `kill -9` after four
inputs, copies only its journal away, and resumes it on the second box and locally. The state of the
program is a function built up from its inputs, which exists only in the dead machine's memory; the resumed
machines rebuild it by running the same code on the journal. The recorded run and what it does not show are
in [deep/vat/DEMO.md](deep/vat/DEMO.md): three machines, two instruction sets, the same seven output lines,
and a different continuation when one byte of the journal is changed. It needs two hosts reachable by
`ssh` (`VAT_A`, `VAT_B`) with a C compiler, and `VAT_SCRATCH` set to a scratch directory.
`deep/vat-eval/demo.sh` does the same to CakeML's read-eval-print loop, a program that compiles and
installs new code while it runs, killed in the middle of a declaration. That one uses the release compiler
binary, no theorem covers it yet ([OPEN.md](OPEN.md), O18), and its run is not recorded in the tree.

**The state worker.** One long-lived CakeML process holds the routing table, permission table and custody
records of a dataflow graph. Python still schedules the graph and computes the node functions
([worker/TRUST-PYTHON.md](worker/TRUST-PYTHON.md)). Needs Python 3.10 or later and a C compiler; the
verified assembly is bundled and links on arm64 and x86-64, Linux and macOS.

```sh
python3 examples/reactive_view.py         # a small reactive display over the worker
python3 examples/membrane_interaction.py
python3 tests/always_accept.py            # the same two against a worker that accepts everything:
                                          # both outputs change, so the proved checks matter
```

**The first-run prototype.** Python scenarios over eleven stateless CakeML functions. They run, and they
are scenarios: each script writes its own programs and inputs. For at least 35 of the 93, a worker that
accepted everything would print the same thing; another 38 could not be run where that was measured
([OPEN.md](OPEN.md), O13).

```sh
make demo        # a three-address board moved between two processes
make grow        # a request over the first-order calculus
make handoff     # an instruction table stopped at a yield
```

`make witness`, `make transport` and `make escrow` need a Candle binary and were not run for this page.
`make spatial` serves a page built by Python from a database.

## What is proved

Plain statements. "Recorded" means the tree's own documents say the theory was built on a build box at the
pinned versions with no `cheat`; [records/BUILD.md](records/BUILD.md) covers only the first-run trees, and
no build log for `deep/` or `worker/` is committed ([OPEN.md](OPEN.md), O14).

**About the vat program** (`deep/`, over upstream CakeML's own semantics; nothing there defines a language
or a machine of its own). Recorded.

- *Resume by replay* (`resume_by_replay`, `deep/hol/t1/resumeReplayScript.sml`). Take a CakeML program
  that does not use `Eval` and never reaches a type error, loaded on machines A and B. If A has received a
  list of replies, then feeding B the same list leaves B at the same point of the source program's
  interaction tree as A, asking the same questions on the way, or B ran out of memory during the replay.
  This follows from upstream's compiler theorem for interaction trees and a short lemma about cutting
  trees; it is not a new compiler result.
- *The vat program keeps its journal for ever* (`vat_prog_vat_tree`, `deep/hol/node/vatLoopScript.sml`):
  at every point where its tree takes input, a live input is written to the journal before the program
  continues, and continuing after it is the same tree as reading that record back from the journal. The
  proof is a coinduction over the event loop whose invariant is that the state, a CakeML closure built by
  the inputs so far, is a total function on bytes.
- *A crashing node refines one run* (`vat_prog_crash_refinement`): however often the node crashes and
  restarts from its journal, each incarnation's outputs are outputs of the one sequential run on that
  journal. This is about the source program's tree, not yet the machine.
- *The binary is the compiler's output* (`vat_x64_compiled_thm`, `vat_arm8_compiled_thm`,
  `deep/hol/compile/`): the verified compiler, evaluated inside the logic on the program, yields the
  assembly that is checked in. The type inferencer accepts the program (`vat_prog_infers`).
- In progress, stated as goals where not proved: the same for programs that use `Eval`
  (`deep/hol/eval/STATUS.md`); several vats (`deep/screenshot/`, not built).

**About the state worker** (`worker/`, `hol/liveStateScript.sml`). Recorded.

- Any sequence of requests computes the fold of the HOL step functions (`ws_threading`).
- A replaced route never delivers again, a revoked provider stays silent, and a revoked permission does not
  come back, after any later requests (`wire_replaced_route_never_reappears` and three others).
- For every text on standard input, the program writes exactly the specified replies
  (`main_whole_prog_spec`), and the machine code that ships does that or stops early for lack of memory
  (`liveState_x64_replies`, `liveState_arm8_replies`). The parser and the loop are inside the program the
  theorem is about.

**From the first run**, the results that survive reading ([LEDGER.md](LEDGER.md) grades 71 statements: 12
real, 13 routine, 19 textbook, 15 by definition, 12 toy):

- A first-order calculus (numbers, addition, `let`, types that name a row of a fact table; no functions):
  substitution, exact type inference, that a checked term of such a type evaluates to a listed fact, and
  preservation and progress for a five-rule step relation that agrees with the evaluator. The checker and
  the evaluator run in a worker; the step relation does not.
- Termination, by a logical relation, of the simply typed language one worker interprets (it still runs
  with a fuel counter).
- Two small compiler-correctness results, and one adequacy theorem that quantifies over every input of one
  opcode.
- In Agda, in no worker: normalization by evaluation for the simply typed lambda calculus, and a decision
  procedure for typing normal forms in a small dependent system. Nothing is compiled from Agda; in three
  examples Python runs the Agda type checker on a generated module and forwards the numbers it prints.

Not true, whatever older text says: that there is a dependent source language (the Agda "syntax" indexes
each term by its own meaning); that Candle checks any theorem of this tree; that anything about more than
one process is proved outside `deep/`; that membranes, forks, merges or screenshots are verified.

## What is trusted

- The HOL4 kernel and Poly/ML; the definitions of CakeML's semantics and of the x64 and ARMv8 machine
  models.
- That the assembler, linker and loader put the proved bytes in memory as the compiler theorem assumes
  (`installed`), and that the hardware is the modelled instruction set.
- The C: about a hundred lines of foreign-function code for the vat (`deep/vat/vat_ffi.c`), CakeML's
  `basis_ffi.c` for the state worker, and the operating system under both.
- For the vat: that the program never reaches a type error (`safe_itree`, assumed; [OPEN.md](OPEN.md),
  O19), and that the journal write is atomic.
- For the state worker: that replies are written before the next request is read (the theorem fixes the
  whole output for the whole input and cannot say this), and the contents of any snapshot it is given.
- Either machine may stop for lack of memory at any point. Nothing bounds it.
- Every machine in the cluster. There is no defence against a dishonest one.

## What is Python and unverified

All of `runtime/`, `calculus/`, `cluster/`, `candle/` and `examples/`: about 24,000 lines in `runtime/`
alone. That includes everything called a membrane, a journal, custody or a store outside the state worker;
the scheduling and node functions of the dataflow graph; the "cluster", which is one process that
serializes requests; and the choice of what to ask each worker. The rule from here on is that new Python is
transport only, and anything that decides something is HOL and CakeML.

## Map of the tree

| Path | Contents |
|---|---|
| `deep/` | The machine being built: the vat program, resume by replay, crash refinement, `Eval`, several vats. Start at [deep/README.md](deep/README.md). |
| `worker/` | The state worker's whole-program and machine-code theorems. [worker/README.md](worker/README.md). |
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
cap.

- `deep/`: set `HOLDIR` and `CAKEMLDIR` and run `Holmake` in a `deep/hol/<dir>`. `deep/hol/dev/hm.sh
  <dir>` syncs one directory to the host named by `LIML_BOX` and builds it there detached, with a PID file
  and a log; see [deep/hol/dev/LANES.md](deep/hol/dev/LANES.md). `deep/hol/t1` needs CakeML's
  `backend_itreeProof`; `base`, `vat` and `node` need only `semantics/`.
- `worker/`: `Holmake liveStateProofTheory.uo liveStateArm8ProofTheory.uo` in `worker/`; needs `basis`,
  `cv_translator` and the x64 and arm8 backend proofs (about 20 GB at peak).
- First-run trees: `make proof` (`hol/`), `make translation` (`cake/`), `make cubical`; what failed is in
  [records/BUILD.md](records/BUILD.md).
- `make static-gates` takes seconds and needs no prover: every live theory is reachable from a root, no
  new term datatype has appeared, links resolve and [OPEN.md](OPEN.md) parses.

A passing build means the proofs check. It does not mean a statement says anything. Before proving a
theorem, write it down and ask: with the names removed, is it a textbook fact; does it hold by unfolding a
definition; is it about code that runs; would replacing the proved check by "accept" change a
demonstration.

## Where it is going

In order ([OPEN.md](OPEN.md) has the full list): one journalled vat that takes any certified step function
as its resident, replacing the two that exist; resume by replay for programs that use `Eval`, so that
residents can be installed while the vat runs and Candle can run inside it; several vats, and saving and
restoring them at a consistent moment; a display drawn by verified code, so that there is an interface to
take a screenshot of; saving a heap instead of replaying a journal; and one typed language, with requests
to other vats, compiled to the vat. After those: upgrade with requests pending, outputs exactly once, forks
whose outputs are held back until one is chosen, replies checked against a type, and theorems as values
passed between vats.
