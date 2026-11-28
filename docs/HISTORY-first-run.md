# History: the first run

This is the front page of the repository as it stood after the audit of the first run, moved here unchanged
apart from link targets when [README.md](../README.md) was rewritten. It is the account of what one
unsupervised overnight run produced, with the tables of workers and opcodes. Its section on work in progress
on other branches is out of date: both branches are merged, and the current state is in the README,
[AMBITION.md](../AMBITION.md) and [OPEN.md](../OPEN.md). The two lines that follow are the owner's.

i still want to explore some of the constructions and techniques more but this is a canonical example repo of gpt-6.2-astra being almost worse than useless when left to its own devices.

agentslop:

# Live Image ML

This repository is the output of one overnight run (27 to 28 November 2026): a model supervisor and 556 subagents, about 2,080 commits and 310,000 lines. The goal was a verified, distributed live-image machine built from HOL4, CakeML and Candle. That machine does not exist here. What exists is:

- twelve small CakeML programs ("workers"), each a pure function from a list of natural numbers to a list of natural numbers, translated from HOL4 with a certificate;
- HOL4 theories about those functions and about models nothing runs (978 theories, 613 of them connected to a worker);
- a Cubical Agda development (997 modules, 330 of them imported from the root);
- a Python prototype (about 24,000 lines in `runtime/`) that holds all the state and runs the scenarios in `examples/`.

[LEDGER.md](../LEDGER.md) takes each theorem the earlier version of this page leaned on and says what it states with the project's vocabulary removed. [OPEN.md](../OPEN.md) lists what is not done. [METATHEORY.md](../METATHEORY.md) gives the statements that carry weight. [records/BUILD.md](../records/BUILD.md) says what was built, where, and what failed.

## What is proved about code that runs

**A first-order calculus with a checker in the worker.** `rc_term` in [hol/residentCalculusScript.sml](../hol/residentCalculusScript.sml) has variables, numerals, addition, `let`, and two forms for evidence. Its types are `RNat` and `RGround r q`, where `r` and `q` are terms; a closed value of type `RGround r q` is a row `(r, q, v)` of a fact table. There are no functions and no recursion. For this calculus HOL4 proves the substitution lemma, soundness of typing for the evaluator, that the type inference function accepts exactly the typable terms, that a checked term of ground type evaluates to a listed fact, preservation and progress for a step relation, and that stepping does not change the evaluator's result. The checker and the evaluator are opcodes 17 to 20 of `vat-worker`. `python3 -m calculus.check` runs them.

**One adequacy theorem that quantifies over every input.** `translated_move_observation_exact` in [cake/requestMoveExecutionScript.sml](../cake/requestMoveExecutionScript.sml) says: for every list of numbers `ws`, the compiled closure applied to `22 :: ws` returns a success reply `[1; k; ...; v]` if and only if `ws` is the encoding of a request whose two keys type-check, have equal normal forms, are supported by listed facts at both ports, and whose body type-checks and evaluates to `v`. The host cannot obtain a success reply by sending words its encoder would never produce. The theorem is about the closure value under CakeML's source semantics. It does not cover the 24-line input harness, the C runtime, or the compiler (see "What is not connected").

**Termination for the function worker's language.** `fc_term` in [hol/conversionFunctionScript.sml](../hol/conversionFunctionScript.sml) is a simply typed lambda calculus with closures and two base types. `fc_fundamental` in [hol/conversionFunctionTotalScript.sml](../hol/conversionFunctionTotalScript.sml) proves by a logical relation that every well-typed term evaluates to a value. `fc_received_computes` extends this to closures received from outside that pass a type check. `function-worker` runs this language. It still runs with a fuel counter; the termination theorem has not been used to remove it.

**Two small compiler-correctness results.** Conversion scripts (sequence and branch over actions) compile to a jump machine, and running the compiled code agrees with the source evaluator (`csc_small_step_exact`, `csw_compile_exact`; opcode 33). For instruction tables that can yield, running `n + m` steps equals running `n` steps, saving the tape at the yield, and running `m` more from the tape (`cr_sem_split`, a local lemma; opcode 27).

**A translator certificate for each worker.** For each of the twelve worker functions the CakeML translator produced a theorem that the generated closure computes the HOL function on every input, and a theorem that the exported declarations evaluate to an environment containing that closure. For `vat-worker` a further theorem says the bytes of `cake/kernel.sexp` parse back to those declarations under HOL's model of the s-expression parser.

## What is proved in Agda

**A normalizer.** [cubical/PureLambda.agda](../cubical/PureLambda.agda) and the `PureLambda*` modules give normalization by evaluation for the simply typed lambda calculus with binary products over two base types, with beta and eta. It is sound (`normalizes`: a term is convertible to its normal form), complete (`nf-invariant`: convertible terms have equal normal forms), and yields `decide-conversion`. This is a standard result, done in full.

**A dependent type checker for normal forms.** [cubical/GenerativeTelescope.agda](../cubical/GenerativeTelescope.agda) defines type codes over those simply typed terms. A type may mention a term in one place: `reply k`, for a term `k` of the first base type. There are dependent function and pair types, telescopes, and a typing judgment with a conversion rule. [cubical/GenerativeNormalCheck.agda](../cubical/GenerativeNormalCheck.agda) decides typing for terms in normal form, with a proof in the negative case that no derivation exists. It is the one place where dependent typing is done on real syntax. It was written near the end of the run and was not imported from the root until this branch.

**How these two are executed.** No worker runs them, and nothing is compiled or extracted from Agda. Python reaches them by running the type checker. `calculus/generative_source.py` writes an Agda module that contains a request as constructor applications and defines `words` as a decoder applied to it. Checking that module makes Agda evaluate the decoder, which decides the typing of the request's four terms in the telescope system (`GenerativeWireRequest` calls `GenerativeAnnotatedRequest.At.receive`, a checker for annotated terms) and encodes the result as a list of numbers. The modules imported this way include the normalizer and the normal-form checker; this audit did not trace which of their functions each example evaluates. Python reads the list from Agda's output and passes it to `generativeFrameWorker`. This happens in `examples/generative_vats.py`, `generative_cursor_vats.py` and `generative_trace_choice.py`, and in `calculus/guarded_query.py` and `calculus/generative_compact.py`. It needs Agda 2.8.0 and the cubical library at run time. A vat without Agda accepts the issuer's statement that the check was done (`runtime/generative_publication.py`). The 14 modules that Python imports this way and their dependencies (103 modules, 81 of them reachable from the root only through these imports) are in the live tree for this reason. Apart from the normalizer and the checker they have not been graded.

**Standard facts.** The Agda and HOL trees also prove, under the project's names: the dependent universal property of a pushout; that the nontrivial double cover of the circle has no section; that an infinite run is the limit of its finite prefixes; a Cantor diagonal argument against a universal decoder; that a function factors through another exactly when it is constant on its fibres; that a function respecting a relation respects its equivalence closure. They are correct. The ledger names each.

**A "dependent source language" that is not syntax.** [cubical/DependentSyntax.agda](../cubical/DependentSyntax.agda) indexes each term by the Agda function it denotes, and `meaning` returns that index. Soundness and adequacy statements about it hold by definition. [cubical/ResidentLanguage.agda](../cubical/ResidentLanguage.agda) builds trees of requests over those terms; its adequacy theorems relate two functions defined by the same recursion. 140 of the 330 live Agda modules import one of these two files, directly or through others.

## What the workers decide

Every worker is stateless. The Python host passes all state in on each call. `vat-worker` and `function-worker` are started once per call; the others serve one line per request.

`vat-worker` is a dispatcher on the first word ([cake/vatWireScript.sml](../cake/vatWireScript.sml), `vat_wire_def`):

| Opcodes | Function | What it computes |
|---|---|---|
| 0 to 3 | `candidates`, `issue`, `restore` | Moves on a board with three addresses and three events, and a check of a recorded path against the event list. |
| 4 to 6 | `program_valid`, `run_program` | A stack-depth check and an evaluator for lists of five instructions (`home`, `first`, `tip`, `flip`, `if-arrival`). |
| 7 | `admit_row` | Whether a row is a given 7-word prefix followed by one word. |
| 8 | `eval_expr` | A stack evaluator for arithmetic over rows. |
| 9 to 16 | clock, fibre, regraft, settlement, view, witness, transport | One finite check each. For example, 9 checks that a ranking respects a list of edges, and 11 compares a version number and two bits. |
| 17 to 20 | `rc_decide`, `rc_inst_check`, `cv_decide`, `rc_run_inst` | Type checking, instantiation and evaluation for the ground calculus. |
| 21 to 23 | `rq_run`, `rq_move`, `rg_run` | A request over the ground calculus: check two keys, compare their normal forms, look up support, evaluate the body. |
| 24 to 26 | `ss_solve`, `ss_extend`, policy admission | A bounded search for a strategy and a check of one. |
| 27 | `oi_wire` | A bounded run of an instruction table with ask, put, stop and yield. |
| 28, 29, 32 to 38 | frames, reply protocol, conversion scripts, coordinates, regraft service, futures | One packet format and one decision function per scenario. |

The other eleven workers:

| Worker | Entry function | What it computes |
|---|---|---|
| `function-worker` | `fct_service` | Applies one typed closure package to another, with fuel. |
| `interactionNetWorker` | `inet_wire`, which calls `iplan` | `if bound = incoming and allowed and prior < cursor then (2 if reacts else 1) else 0`. |
| `interactionResidentWorker` | `rrx_wire` | Compiles a description of a finite process and replays a recorded run against it. |
| `chartSafetyWorker` | `csw_wire` | Solves or checks a ranking certificate for a finite graph. |
| `clockPartitionWorker`, `clockMergeWorker` | `pcp_wire`, `pcm_wire` | One check each over a table of rows (`pcp_words_check`, `pcmv_service`). |
| `clockProofTransformerWorker` | `cpe_execute` | A bounded search for a point at which two encoded programs differ (`cpe_check`). |
| `sectionViewWorker`, `generativeFrameWorker`, `observationPlanWorker`, `circleTransportWorker` | `saq_service`, `gpg_service`, `opp_wire`, `ct_wire` | Packet checks that this audit did not read. |

## What is Python and unverified

- All state: epochs, grants, revocation, custody, journals, SQLite stores, the dataflow graph, queues and callbacks. In `examples/reactive_view.py` the worker evaluates the three-line `iplan` rule; the graph is the 722 lines of `runtime/interaction_net.py`. In the membrane examples the native calls are row admission (opcode 7) and a version comparison (opcode 11); the membrane logic is 2,074 lines in `runtime/membrane_*.py`.
- The choice of which question to ask a worker, and the encoding of strings as numbers.
- The cluster: `cluster/host.py` is one trusted coordinator that serializes requests to each process.
- Every example. An example is a script that builds its own programs and inputs and prints the result.

HOL4 has theorems about epochs, revocation and custody (`replaced_route_never_reappears`, `revoked_never_resurrects`, `ec_step`). They are about HOL functions that are not translated and that Python does not call.

`make mutation` measures how much the examples depend on a proved check. It replaces each native check's refusals by acceptance and reruns every example. On the build box, of 93 examples: 20 change their output, 34 never see a refusal from any worker, 1 never calls a worker, and 38 could not be run there (33 need a Candle binary, 3 need Agda, 2 need arguments). The table is [records/mutation/accept-mutation.log](../records/mutation/accept-mutation.log).

## What is not connected

- **Agda and the binaries.** No Agda definition is compiled or extracted. The only link is the run-time call described above: Agda prints a list of numbers and Python forwards it to a worker. Nothing proves that the format the Agda decoder writes is the format the HOL function reads. Two Agda modules contain hand-written copies of `rc_term`; nothing proves the copies match the HOL definition.
- **Agda and HOL.** The two developments share vocabulary and no theorems.
- **The worker and the machine code.** The certificates are about a closure in CakeML's source semantics. The input harness is unverified CakeML. CakeML's compiler-correctness theorem is not instantiated for any shipped assembly file, and there is no theorem about a whole program, its I/O, or the C runtime.
- **HOL models and the Python that plays their part.** See above.
- **Candle.** `candle/` holds two HOL Light scripts with eleven small lemmas and Python that generates goals for a Candle process. According to `candle/README.md` they were checked once on another machine. No HOL4 theorem from this repository is checked by Candle, and no theorem is a value inside a running program. This audit did not run Candle.
- **A language.** There are 23 datatypes of terms, expressions or programs in the live tree ([LANGUAGES](../LANGUAGES)). The metatheory above is spread over five of them. No typed language with functions is compiled to a worker.

## Work in progress

Two efforts start on items in [OPEN.md](../OPEN.md). Neither was rebuilt or reviewed for this page; the descriptions below are taken from their own documents.

**`real/state-in-the-worker`** (O5 and O6, for one worker). One long-lived worker per graph holds the slot bindings, cursors, grants and custody heads that `runtime/interaction_net.py` holds here. Its documents state: a theorem that any sequence of calls computes the fold of the HOL step functions (`ws_threading`); a whole-program specification over standard input and output with the parser and loop inside the verified program (`main_whole_prog_spec`); and CakeML's `compile_correct` applied to machine code produced by the compiler evaluated inside HOL, for x64 and ARMv8 (`liveState_x64_replies`, `liveState_arm8_replies`). `tests/always_accept.py` there runs `reactive_view` and `membrane_interaction` against a build in which every check accepts, and both outputs change. Its `worker/README.md` lists what stays trusted: the loader and machine-configuration hypotheses, the C FFI, that replies are interleaved with requests, and that nothing is journalled. The other eleven workers are unchanged.

**`deep/`** (O8 and O9, starting over; merged into `main` after this page was written). A separate tree that defines no language of its own and works over upstream CakeML's semantics. Its `deep/OPEN.md` states: resume by replay for programs without `Eval` is proved from upstream's interaction-tree compiler theorem (`resume_by_replay`), and the file itself says this follows from a short lemma about residuals and is not a new compiler result; a small vat program with a journal satisfies a crash-refinement theorem at the source level (`vat_prog_crash_refinement`); the binary comes from the compiler evaluated in HOL. A demonstration kills that program on one machine and resumes it on two others from its journal. Listed there as open: the link from the source-level theorem to the machine, type safety of the vat program, running out of memory, outputs repeated on replay, and `Eval`. It is not covered by the gates, the ledger or the build record here.

## Layout

| Path | Contents |
|---|---|
| `hol/`, `cake/` | The 613 HOL4 theories that are ancestors of a root in [ROOTS](../ROOTS): the theories translated into a worker, three loaded by the HOL interpreter at run time, and the theories that state what a worker's closure returns. `cake/` also holds the exported programs, the bundled assembly and the link scripts. |
| `cubical/` | The 330 Agda modules imported, directly or not, by `cubical/Resident.agda`. The root imports what it re-exports and the 14 modules Python loads at run time. |
| `attic/` | 365 HOL4 theories and 667 Agda modules that nothing above depends on, moved here unedited. They include a second copy of the normalizer generalized over base types (`ConversionLambda*`) and 303 `Generative*` modules. |
| `runtime/`, `calculus/`, `cluster/`, `candle/`, `examples/`, `tests/` | Python. |
| `notes/` | The 39 topic documents the run wrote. They are in the run's vocabulary and have not been audited. Where they disagree with this page or the ledger, they are wrong. |
| `scripts/`, `records/` | The gates below, and the records of the builds and the mutation run. |

## Run it

Python 3.10 or later, a C compiler and GNU Make. The bundled assembly links on arm64 and x86-64, Linux and macOS.

```sh
make demo        # examples/living_image.py: the three-address board, across two processes
make observe     # examples/revise_instrument.py
make grow        # examples/growing_request.py: a request over the ground calculus (opcode 23)
make handoff     # examples/capsule_handoff.py: an instruction table stopped at a yield (opcode 27)
make halfway     # examples/halfway_conversion.py
make historical  # examples/historical_conversion.py
make refoliate   # examples/refoliate.py
make resident    # examples/resident_query.py
python3 examples/reactive_view.py
python3 examples/membrane_interaction.py
python3 -m calculus.check --help
make test
```

`make witness`, `make transport` and `make escrow` need a Candle binary. At the pinned heap size `make translation` fails on one theory and a cold `make cubical` needs about 60 GB of memory; see [records/BUILD.md](../records/BUILD.md). `make spatial` serves a page on localhost. `make test` was not run for this audit.

## Check it

Pins: HOL4 `a9846ebe221d7c6617188a6bf66f30d5d8136b84`, CakeML `ed31510b3b0d0523283b68ef7066882526d77df9`, Agda 2.8.0, the cubical library v0.9, and CakeML compiler release v3400 for the assembly.

```sh
export HOLDIR=/absolute/path/to/HOL
export CAKEMLDIR=/absolute/path/to/cakeml   # with translator/, misc/cakeml-heap, compiler/parsing/fromSexpTheory
make proof          # hol/
make translation    # cake/, then compare the regenerated kernel.sexp with the checked-in file
make cubical        # AGDA=..., CUBICAL_DIR=...
make static-gates   # seconds; no prover
make mutation       # minutes; links the workers
make metatheory     # static-gates, translation, cubical
make attic-proof attic-cubical   # the attic, against the live tree
```

`make static-gates` runs three checks. `scripts/reachability.py` fails if an Agda module in `cubical/` is not imported from the root or a theory in `hol/` or `cake/` is not an ancestor of a root. `scripts/object_languages.py` fails if a term datatype appears that `LANGUAGES` does not list. `scripts/doc_checks.py` fails on a broken link, on a malformed `OPEN.md`, and on a sentence in this page or `METATHEORY.md` that calls something open without pointing at its `OPEN.md` item.

A passing `make metatheory` means the proofs type-check and those three checks pass. It does not mean a statement says anything; the ledger is where that is recorded, by hand.

`make check-assembly` recompiles the exported declarations with the v3400 compiler (`CAKE_DIR`) and compares the result with the bundled assembly. `cake/compile-native.sh --bootstrap DIR` fetches that compiler.
