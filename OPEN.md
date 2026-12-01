# Open

The hard things between today's tree and what the machine is for ([AMBITION.md](AMBITION.md)). A piece of
work counts if it closes or narrows an item here. A report of progress that closes none says why. This is the
only list: `deep/OPEN.md` and `deep/screenshot/OPEN.md` were folded into it on 30 November, and what the
screenshot work found false is kept in [deep/screenshot/README.md](deep/screenshot/README.md).

Rules of this file. `scripts/doc_checks.py` requires each item heading to be `## O<n>. <title>` followed by
`Status: open` or `Status: closed by <commit or file>`. Numbers are never reused and closed items are not
deleted. An item is closed by a theorem or a measurement a reader can check, named on the status line.
"Narrowed" notes say what was proved and what is left; the status stays open until nothing is left. The
steward keeps the order; whoever does the work edits the item (lock the file on the bus first). "Built"
means compiled on a build box against HOL4 `a9846ebe` and CakeML `ed31510b` with no `cheat`.

Before stating a theorem for an item, apply the four tests in AMBITION.md: not a textbook fact with the names
removed; not an unfolding of a definition written for it; about code that runs; replacing the proved check
by "accept" changes a demonstration.

# Order

Most important first. "Owner" is the peer working on it now; "none" means nobody is.

| # | Item | Owner | Why here |
|---|---|---|---|
| 1 | O23 Fork with outputs held back, and choosing one | fork | Narrowed: spec machine, partial guesses, reply slot, the gate in the running display, demo with control and tooth; merge and running trunk open. |
| 2 | O11 New cases while a program waits: upgrade in use | upgrade | Code replacement runs; the obligation is proved for one counter only. |
| 3 | O8 Save a running heap | none | Every resume, fork, upgrade and capture still replays whole journals. |
| 4 | O2 One typed language with requests, compiled to the vat | none | "Programs as queries"; also what residents are written in. |
| 5 | O31 The `Eval` image that runs is not the one the theorems name | none | `resume_by_replay_eval` exists; the bytes that run are the release binary. |
| 6 | O21 The display: culling, the frame as the residents' state, retire `display_prog` | none | Residents are vats now (living); what is left is items 2, 3, 5-7. |
| 7 | O20 Cuts: the cut in CakeML, partial restores, frozen restore of the running system | none | A cut taken while the vats run is done (living); the cut is still computed in C. |
| 8 | O22 Outputs exactly once | none | Needed before any effect on the outside world is trusted. Fork needs it too. |
| 9 | O24 The vat checks replies against a type | none | The first real guarded hole. |
| 10 | O25 Residents installed at run time | none | Needs O31's program: the vat with `Eval` in it. |
| 11 | O19 The node at machine level; memory | none | (a) is closed; (b) and (c) are left. |
| 12 | O9 More than one vat: what the model leaves out | none | Drops, migration in flight, the transport proved, liveness (markers included). |
| 13 | O10 Theorems as values | none | Follows O31 and O9. |
| 14 | O26 Reordering independent turns | none | The commuting half is built. |
| 15 | O12 Membranes, merge and cull | none | Needs a definition before any proof. |
| 16 | O27 Changing the past | none | Needs a notion of what a turn read. |
| 17 | O28 Counted resources and updates across two vats | none | "Replacing contract systems". |
| 18 | O29 What a run learned by finding nothing | none | Follows O2. |
| 19 | O30 The machine installs its successor | none | Last. |

Closed on 28 November: O17 (one vat), O18 (`Eval` at the interaction-tree level).

Left from the first run, to be finished or retired, in no order: O1, O3, O4, O5, O6, O7, O13, O14, O15, O16.

# Items

## O1. A normalizer and a checker for a dependent language on real syntax
Status: open

The normalizer (`cubical/PureLambda*`) is for simply typed terms. `cubical/GenerativeNormalCheck.agda`
decides typing only for terms already in normal form, in a system where a type can mention a term in one
constructor. `cubical/ReflectedCalculus.agda` is a dependent syntax with no normalizer. On 2026-11-30 every Python file was moved, unedited, to `attic/python/` at its old path (413 files). What stopped
working as a result, until ML versions exist: the Makefile targets that ran it (`demo` and the other first-run
example targets, `test`, `differential`, `check-assembly`, and the gates `static-gates` and `mutation`, including
the document checks that enforce this file's format); the first-run worker launchers under `cake/` and
`cake/compile-native.sh`; and the scripted parts of `deep/display/demo.sh`, `deep/living/demo.sh`,
`deep/living/eval/demo.sh`, `deep/fork/demo.sh` (and the interactive fork front end, which was `fork.py`),
`deep/vat/demo.sh` and `deep/screenshot/board/board.sh`, which used Python to drive a terminal or compare
output. Running the display, living display and board by hand (`build.sh`, `living.sh`, the binaries) does not
use Python. The HOL and Agda builds do not use it.

Closing this means:
one syntax with decidable equality, dependent functions and pairs, a proof that every well-typed term has a
normal form, and decidable conversion and type checking for arbitrary terms. It should be done in HOL4 so
that the checker can run in the vat (first step: no universe, where the logical relation is definable by
recursion on types). Do O2 first: a dependent checker for a language nothing runs repeats the first run.

## O2. One typed language with requests, compiled to the vat, with a correctness theorem
Status: open

The only languages anything runs are a first-order calculus, simply typed closures interpreted with fuel,
conversion scripts and instruction tables; every other feature of the first run was a numbered opcode.
Closing this means: one source language with functions, data types and a request construct whose reply type
depends on the request; a checker that runs in the vat; a compiler to CakeML; and a theorem relating the
source semantics, as an interaction tree over the request signature, to the tree of the compiled program,
for every program. This is the language of "programs as queries over environments" (AMBITION.md, idea 4).

Designed, nothing built (`design/LANGUAGE.md`, `design/PROTOCOL.md`): the language machine is one translated
turn function `rturn` over a first-order image, hosted once by `host_prog`, so code is state and every
program is a vat of the one compiled program on both instruction sets; `Eval` is a compile tier behind
`compiled = interpreted` (O31 leaves the critical path). The documents state, as unbuilt HOL drafts, the
theorems that would close this item (T1(b), T2) and the general forms of O11 (T4), O24 (T2), O25 (T5, T6),
with capability safety (T3). First step that narrows the item: the widened base and `rturn` with T1(a).

**State of the resident language's metatheory (2026-12-01).** `res/hol` runs (derived) with: typing of live
configurations (arms, filled holes, upgrades are checked against the suspended strands they touch); authority
checked when an effect leaves a branch, against the origin's present facet table; forks of several vats
joined on a colour cut. `resBase`, `resSyntax`, `resText`, `resCodec` have built in HOL; the rest has not, and
no theorem about the new definitions is written in HOL. Still open here: the declarative type system and
`res_safe`; the enactment and confinement theorems; the source machine `sstep` and T1(b), T6 (T6 is false as
stated: true only up to renaming of allocated numbers); the `res/hol`-`desk/hol` include loop that stops the
box build. Exact list: `res/hol/BUILD-QUEUE.md`.

## O3. One object language
Status: open

`LANGUAGES` lists 23 term datatypes in the live tree, and Python has two more. The substitution lemma,
preservation, progress, termination and normalization are each proved for a different one. Closing this
means the count in `scripts/object_languages.py` is 1 (the language of O2), or each remaining language has a
proved translation into it, or it is in the attic.

## O4. Replace the meaning-indexed syntax
Status: open

`cubical/DependentSyntax.agda` indexes terms by their denotations, and 140 of the 330 live Agda modules
depend on it or on `ResidentLanguage.agda`. Statements about it named soundness, adequacy or initiality hold
by definition. Closing this means those modules are restated over the language of O2 or moved to the attic.

## O5. A theorem about a whole worker program
Status: open

Narrowed: the state worker is now a vat (O17) and its theorems go from the step function through the parser,
the reassembly of requests that span records and the loop to the machine code that ships
(`ws_vat_serves`, `ws_vat_x64_serves`, `ws_vat_arm8_serves`, `worker/README.md`). The standard-input build
and its `whole_prog_spec` theorem are deleted. Left: the eleven stateless workers still use an unverified
input harness (`cake/harness.cml`) and a release compiler binary. They should become residents of the one
vat or be retired, not each get a theorem of their own.

## O6. State lives in Python
Status: open

Narrowed: the binding table, permission table, grant law, guarded targets and custody heads of the
interaction graph are in the state worker, which is journalled (O17) and has a snapshot (`ws_resume_exact`).
Store grants, guarded writes and membrane writer custody are decided by the worker (6a4d7e4). Left, listed
in `worker/TRUST-PYTHON.md`: scheduling and fan-out, output ports, node functions, everything else in
`runtime/membrane_*.py`, the stores and the cluster host; the store worker is durable only through a dump
row that Python writes; a crash between a worker reply and the SQLite commit has no idempotent regraft;
`ws_vat_serves` covers one sender, not records of several senders interleaved.

## O7. Agda and HOL say nothing to each other
Status: open

Two Agda modules contain hand-written copies of the first-order calculus; nothing checks them against HOL.
Nothing in Agda is compiled or extracted; Python runs the Agda type checker and forwards the numbers it
prints. Closing this means a mechanical export with a check, or the Agda side is retired to the attic as
description. Nothing new should be proved in Agda about a language the machine does not run.

## O8. Save a running heap
Status: open

Narrowed: a vat is killed and resumed on another machine and another instruction set by replaying its
journal, for the closure vat (`deep/vat/DEMO.md`), the display (`deep/display/README.md`) and the three-vat
board (`deep/screenshot/board/DEMO.md`). The theorems are `resume_by_replay` (`deep/hol/t1`),
`vat_x64_arm8_resume` (`deep/hol/safe`, hypotheses: the two machine configurations and the two `installed`
facts, nothing else), and `resume_image_is_state`: the state reached after a nonempty replay is a concrete
small-step state (store, stamps, environment, continuation stack). The state worker has a snapshot of its own
data (`ws_resume_exact`, requests 13 and 14), which is a resident saving its state, not the vat saving a heap.
Left, and it is the real item: write the vat's state to bytes and read it back. `capture` at a point where the
program waits for input, `restore` on a machine with the same compiled code, and the theorem that the restored
machine's remaining tree is the original's (up to stopping for lack of memory). First step: at CakeML's
`dataLang` level, where a copying collector with a byte buffer as its to-space is the marshaller; then lift
through `data_to_word`. For a program with `Eval` there is no first-order state at the tree level at all
(`resume_image_is_log` names the residual only by program and reply log; upstream has no small-step semantics
with `Eval`), so an `Eval` image needs one first. Until this exists, restore cost is linear in the journals, and
epochs, revisions and click counts in the board are bytes with no wrap-around rule.

## O9. More than one vat
Status: open

Narrowed: the specification machine for several vats exchanging messages is built
(`deep/screenshot/hol/sys/vatSysScript.sml`: every reachable state is a replay of its logs, `reach_minv`;
steps of different vats commute, `mstep_comm`). A cluster of journalling nodes that crash at any step, with a
spool transport that drops a repeated emit by sender and index, acknowledges by journal entry and delivers in
any order, refines it and is refined by it (`cluster_step`, `cluster_refines`, `cluster_complete`,
`restored_related`, `deep/screenshot/hol/sys/vatClusterScript.sml`; `related` is a weak bisimulation with crash
and replay silent). Every vat in the tree (closure vat, display, worker, board) has `vat_tree`, so it is a
vat of this machine. Left: a network that drops (the spool is a durable queue in the model); the transport
(`machine/core/src/legacy.rs` and `wide.rs`, Rust since 1 December) is the model's `cstep` by reading and by test
(kills inside any file operation, loss of power, a full disk, a torn record: `machine/core/tests`), not by proof;
a network between machines exists as a device (design/MACHINE.md section 10) and no vat transport uses it yet; moving a vat between nodes while messages are in flight;
every message to a live vat is eventually consumed under a fairness assumption; the machine-level trees (out
of memory).

## O10. Theorems as values
Status: open

Candle runs as a separate process on restatements of eleven lemmas. No theorem of this tree has been
checked by Candle, and no theorem is a value held by a running program. Closing this means: marshal and
unmarshal of theorem values inside the Candle kernel with the kernel invariant preserved; that invariant
monotone when definitions are added; one cluster-wide list of definitions; and, for every run of the
cluster, every theorem any node prints is valid. First step that needs nothing else: get the definition of
the specification machine of O9 into Candle, so that a statement about the machine exists inside it.
Candle's top level is the CakeML read-eval-print loop, so a Candle vat is O31's program.

## O11. New cases while a program waits
Status: open

The founding question was "which predicates survive when the fibre grows". Asked about predicates it has a
textbook answer, and the four facts proved in the first run are that answer and its relatives. The statement
with content is about a continuation: a CakeML resident is waiting for a reply of a datatype; the datatype
gains constructors (or the reply passes through an adapter from a new type); after the upgrade the
continuation behaves exactly as before on old replies, all stored values and pending continuations are
still well typed, and the replies that need new code are exactly the new constructors (those the adapter
rejects). The upgrade is one step of the specification machine. Start from upstream's `repl_types`.

Narrowed only in the trivial direction: `upgrade_then_cut` (`deep/screenshot/hol/live/vatLive`) covers a new
program that replays the old logs to a state of its own; pending messages all survive and later captures
restore under the new code. It holds by the definition of `upgrade` plus `cut_reachable_from`. A new program
that does not replay the old journal (a state migration, a changed message type, a changed wiring) is not
treated, and that is where the item has content.

Narrowed (`deep/upgrade`, `deep/hol/upgrade*`), for a replacement binary, not a change inside a running
image (that is O25, `deep/living/eval`): a vat's process is stopped at any point and a binary compiled
ahead, carrying the old turn and the new one (`vturn`), is started on the same journal and spool; the
upgrade is a journal record. For a counter that waits on a keeper's reply, with the
reply datatype grown by a constructor and a migration that adds a field: on every journal without an upgrade
record the machine of the new compiled program emits exactly what the old one emits, in corresponding states
(`counter_binaries_agree`, about `itree_semantics` of both programs); at a pending request the new code agrees
with the old exactly on the replies that are not the new constructor (`counter_obligation`, about the HOL
turns); a new-case reply that reached the old code is recovered from the journal at the upgrade, and a lax
twin that does not keep it loses it (`counter_reply_early`, `counter_lax_differs`); a non-conservative upgrade
makes the record's position observable and new code alone does not replay the old journal
(`keeper_position_matters`, `keeper_unrecorded`, `keeper_old_consumed_upgrade`); the programs type-check in
the logic and resume across arm8 and x64. Runs: arm64 then x86_64 after `kill -9`, with both teeth.
Left: code arriving inside a running process (O25: here it is compiled ahead into the new binary); the
obligation theorem for every resident whose reply type extends the old one, not only this counter; the
`repl_types` statement (stored values and closures typed across a datatype redefinition in the REPL); the
counter drawn by the living display's compositor instead of `deep/upgrade/live.sh`.

## O12. Membranes, merge and cull have no definition
Status: open

`runtime/membrane_*.py` is about 1,400 lines of feeds, custody and returns. The HOL side is a lemma that
filtering a sequence by a range gives a sorted list. Closing this starts with definitions, reviewed before
any proof: a membrane as a boundary with an interposition law (every message crossing it is seen by it, and
withdrawing it cuts every path); merge as either a declared three-way function on data or the replay of a
fork's inputs on the trunk (pick one, AMBITION.md idea 3); cull as a restriction with the theorem that the
recipient's behaviour depends only on what was sent. Culling inside the display is O21 item 3.

## O13. Examples that do not depend on a proved check
Status: open

`scripts/mutation-known.txt` lists 73 of the 93 examples: 34 in which no worker refuses anything, 1 that
calls no worker, and 38 that could not be run on the build box. For the first 35, a worker that accepted
everything would give the same output. Closing this means the list is empty, by making each example
exercise a refusal that matters or by deleting it. New demonstrations state their own control (what changes
when the check is replaced by "accept"), as `deep/vat/DEMO.md` and `tests/always_accept.py` do.

## O14. The whole tree has never built clean
Status: open

See `records/BUILD.md`. Closing this means every live theory builds on one machine from a clean checkout
with the log committed under `records/`, including `deep/` and `worker/`, whose builds so far are recorded
only in their own documents and on the bus.

## O15. The function worker still runs on fuel
Status: open

`fc_fundamental` proves termination, and `function-worker` takes a depth from the host and refuses when it
runs out. Closing this means the translated function is the total evaluator, or the worker is retired with
O3.

## O16. Unread statements
Status: open

Not read by anyone: the 57 theories in section 4 of `ROOTS`, everything in `attic/`, and `notes/`. A sample
of 320 HOL theorems found 4% with independent content. Closing this means each root in section 4 has a
ledger line or is moved to the attic.

## O17. One vat, one protocol
Status: closed by `deep/hol/host/vatHostScript.sml` (`host_prog_host_tree`) and 1c04111

One generic vat program, `host_prog P tn inn bn = P ++ shim_decs ++ host_decs`, takes any translated pure
turn function `state -> 64-byte record -> state # message list` as its resident. `host_prog_host_tree` (built,
no hypothesis beyond the translator's certificates and two syntactic side conditions, discharged by
`vatHostLib.host_prog_thms`) says its interaction tree is the journalling vat whose resident is that
function: a turn's messages are emitted before the next record is asked for, and `mrun` on any journal is the
turn folded over it (`host_prog_mrun`). The display (`display_prog`), the state worker (`ws_vat_prog`) and the
board (`board_prog`) are instances; the worker's standard-input twin and its `whole_prog_spec` theorem are
deleted (1c04111). Requests longer than one record are reassembled by the worker's resident
(`ws_vat_replies`), not by the host. The first closure vat (`deep/hol/vat/vatProgScript.sml`) has its own loop
over the same shim and record format, because its resident is a closure, not a translated function.

## O18. `Eval` at the interaction-tree level
Status: closed by `deep/hol/evalc/evalFinalScript.sml` (`resume_by_replay_eval`)

Upstream's interaction-tree semantics has no `Eval` case and its compiler theorem assumes there is none.
Built, with no hypothesis on `eval_state`: `evaluate_lext` (the big-step semantics is continuous in a list FFI
oracle, through `Eval`); `itree_of_sem_spec` (`deep/hol/eval/oracleSpec`: the tree read off `semantics_prog` by
probing with list oracles has upstream's three-clause trace characterisation); `itree_of_sem_agrees`
(`deep/hol/evalc/evalItree`: it is upstream's tree when there is no `Eval`); `itree_compile_correct_eval`
(upstream's `compile_correct_eval` lifted to `prune` for a program compiled with an `Eval` configuration);
`resume_by_replay_eval` and `migration_prunes_source_eval`. How deep the last step is: given a `prune` between
source and machine trees, resume follows from "`prune` is closed under residuals along well-formed paths", a
short coinductive lemma; the content is in getting that `prune`. What is left is about the program that runs,
not about the semantics: O31 (which bytes), O8 (a first-order state for an `Eval` image), O25 (the vat with
`Eval` in it). Both machines share one `Eval` configuration, and upstream supports `Eval` on x64 only.

## O19. The node at machine level, and memory
Status: open

(a) Closed: `infers_safe_itree` (`deep/hol/safe/vatSafe`: a program the inferencer accepts, evaluated in the
logic, never reaches a type error, through upstream's inference and type soundness), with instances
`vat_prog_safe`, `display_prog_safe`, `ws_vat_prog_safe`. The relation between a live run and its replay is
derived, not assumed (`vrep_total`, `vrep_sound`, `deep/hol/safe/vatReplay`). So `vat_x64_arm8_resume`,
`display_arm8_x64_resume` and `ws_vat_x64_arm8_resume` have only the machine configurations and `installed` as
hypotheses.

(b) Open: the node theorem (`crash_refinement`) runs the source tree. The node that runs
`machine_sem_itree (mc,ms)` and crashes is not stated; it needs a crash refinement that tolerates
`OutOfMemory`.

(c) Narrowed: `itree_compile_correct_exact`, `exact_no_oom` and `resume_by_replay_exact`
(`deep/hol/space/replaySpace`): if the program is `is_safe_for_space` at the limits the machine starts with,
the machine tree is the source tree with no `OutOfMemory` leaf, and B gets through the replay. False as first
stated: "B needs no more memory than A did plus an overhead" does not follow from the compiler theorem, which
relates memory to the source only through `is_safe_for_space`, a property of all runs at fixed limits; a run of
A that happened not to run out says nothing about B. Left: `is_safe_for_space` for a real resident (the closure
vat's state grows with every input, so it holds at no fixed limit; a bounded-state resident such as the board
or the display, or O8, are the ways out); or a per-path statement, safe for space along the journalled replies,
from a cost semantics of the turn.

## O20. Cuts: save and restore several vats
Status: open

For a set of vats behind one interface: a restore from saves that form a cut gives the joint state at that
cut; saves that do not form a cut correspond to no state the system was in; a restore whose references to
other vats point at the live ones behaves as the original paused since the save. And the negative half,
about a real interface program: two states that draw the same pixels and answer the next click differently,
so that the theorem says what a save must hold beyond the picture.

Narrowed (`deep/screenshot/`, see its `README.md`): `cut_reachable` and `cut_inconsistent` (a consistent cut
of a run restores to a state of the system from which the actual state is reachable; an inconsistent one
restores to no state; with the names removed the first is the Chandy-Lamport theorem, stated over upstream's
trees so that it holds of any CakeML program with `vat_tree`), instantiated for the running three-vat board
(`board_live_restore`); `logs_determine` (the journals as ordered lists determine the state);
`same_pixels_different_click` for that program; counterexamples to four natural claims
(`event_without_trace`, `live_moves_unprompted`, `order_matters`, `cyclic_cut_unreachable`, in `vatWitness`); a
capture taken on one machine with messages in flight and restored on a second and on another instruction set
(`deep/screenshot/board/DEMO.md`). Left:

1. ~~**A cut taken while the vats run.**~~ Done for the specification machine and for the living display
   (`deep/screenshot/hol/sys/vatMarker`, `deep/living`): every vat stamps every message with the highest
   colour it has consumed (Lai-Yang; plain markers are not enough without FIFO channels, and the spool
   reorders); `marker_cut`: in every reachable state of painted vats the cut "journals before the first
   coloured record, spools before the first coloured message" is local and consistent; `marker_copy`: the
   same cut computed from copies made file by file at different moments while the vats run, so
   `cut_reachable` applies (`marker_copy_restore`); `host_painted`, `living_painted`, `living_capture`: the
   compiled `living_prog` keeps the discipline, for every vat. Run: `deep/living/demo.sh`, a capture taken
   while a user process clicks, restored live on another machine and instruction set; a copy without markers
   of the same running system has consumed messages its spool lacks, the marker capture none. Left: the cut
   is computed in C to the HOL definition; that every vat eventually takes its marker (liveness).
2. ~~**The display.**~~ `living_capture` is that instance, with the residents as other vats (O21 item 1).
3. **Some vats restored, the others left live.** Not stated.
4. **Frozen restore exists on the specification machine only** (`frozen`). The running "frozen" is the tool
   `screen` reading spool files; no theorem connects them.
5. **Bisimilarity, not reachability.** With `logs_determine` the restore *is* the original at the cut, so the
   statement at the specification level is equality. A bisimulation with content needs the machine-level trees
   (`prune`, out of memory) on both sides: not started.

## O21. A display in verified code

**Pixels (peer `desk`, 2026-12-01, UNBUILT, queued for the boxes).** `desk/hol` takes `compose_visible`,
`redraw_compose` and `press_reaches_visible` from character cells and a flat list to pixels and a tree of
surfaces with regions: `compose_painter`, `cstep_frame`, `hit_inverse`, `press_exact`, with text as regions
(`rgn_row_has`, `char_at_caret`). The definitions run on a Mac through `res/derive`; no theorem there has
been through HOL. Order of work and what is not yet stated: [desk/BUILD-QUEUE.md](desk/BUILD-QUEUE.md).
Status: open

Narrowed. `deep/display` runs: a compositor as a resident of the one vat (`display_prog`, compiled in the
logic for x64 and arm8), with clicks, keys, a click that rewires a surface to another resident, revocation,
moving and raising, and kill and resume across machines (`deep/display/README.md`). Proved about that
program (`display_vat_frame`, `display_arm8_x64_resume` and the theorems of `deep/hol/display`): after any
journal the frame is the painter's composition of the scene; a press reaches exactly the unrevoked peer of
the surface visible at that cell; redraw by damage equals full redraw; an update from before a rewire is
refused for ever; a revoked resident is sent nothing and is not stepped.

Still open, hardest first:

1. ~~**Residents are inside the compositor.**~~ Narrowed by `deep/living` (`deep/hol/living`,
   `livingProg`, `livingc`): `lturn` is one CakeML program for all vats; the compositor holds no resident
   state, a resident is another vat (clock, counter, feed, text field, switch, a second counter), events are
   messages and views reach the screen only as admitted update messages; residents act on their own (the
   clock and the feed on the outside world's ticks, the counter on the feed's messages). Proved:
   `living_prog_host_tree` (so `vatCluster` and the cuts apply), `living_frame` (after any journal the frame
   is the composition of the surfaces as the worker's board has them), `living_press`, `living_capture`
   (O20). Left: `deep/display`'s `display_prog` with built-in residents is still there (to be retired when
   no one builds on it); one program for all roles, so a resident cannot be other code yet (see
   `deep/upgrade`'s per-vat binaries).
2. **The frame is the wires, not the residents.** `compose` draws each wire's last admitted view. "The frame
   equals drawing every resident's state from scratch" needs: every surface whose peer is an unrevoked
   built-in resident shows `res_view` of that resident's state at the end of a turn. Not proved; it is false
   while a resident is revoked, which is the intended meaning of revocation.
3. **Culling.** Every surface is composited and no resident is asked for a view except at attach (kind 5).
   Wanted: only residents with a visible cell are asked, with a theorem that the frame is the same.
   `damage` already gives the rectangles; `visible` gives the predicate.
4. ~~**The board is not the worker's.**~~ In `deep/living` it is: the compositor holds a `ws` and changes
   it only through `ws_step F` (surface i is slot (0,i); rebinding is request 1, admitting a view request 2,
   revoking or granting request 5); `living_board_is_worker`: after any journal the board is
   `ws_exec F ws_init calls` for some calls; `living_rewired_refused_run` is
   `wire_replaced_route_never_reappears` at the running display; `living_revoked_refused` the grant law.
   `living_revoked_stays`: once revoked, a resident stays revoked through any journal in which no ctrl-G byte
   is typed. Left: `deep/display` keeps its own board until it is retired.
5. **The terminal is a model.** `screen_follows` is about a grid applying cell writes. That the bytes of
   `render_op` make a terminal do those writes is trusted. A byte-level terminal model with
   `term (render ops) = FOLDL put` would move the trust to three escape sequences.
6. **Only a terminal.** No framebuffer, image file or browser canvas. Cells are a glyph and a colour.
7. **Views are one row per update message** (60 payload bytes), and a pointer event is one message of 8
   bytes. Larger views need chunking in the resident or a wider record in the host.
8. Fuel: `drain` makes at most 64 deliveries per input event and leaves the rest pending. No theorem says
   the pending queue empties. (`deep/living` has no `drain`: deliveries are messages between vats; that each
   is eventually consumed is O9's liveness.)

## O22. Outputs exactly once
Status: open

A resumed vat repeats the outputs of the turns it replays (`vrep_sound`: the emits along the live run and
along the replay are equal), and an input received but not yet journalled is lost with the machine. In the
cluster, deduplication by sender and index makes the spool exactly-once between vats (`sim_emit_old` in
`vatCluster`); the outside world has no such sink. Closing this means: the journal record is durable before
the output is released; after a crash between the two the output is released again with the same turn
number; and, with a receiver that discards repeated turn numbers stated as a hypothesis, the outside world
sees each output once. A torn journal record is part of the model, not only of the C.

## O23. Fork with outputs held back, and choosing one
Status: open

Narrowed by deep/screenshot/hol/fork, deep/hol/livingfork and deep/fork.

Done, built on hbox, no cheat. `vatFork.fork_refines`: in the fork machine over any vats (branches forked from
the trunk or from each other, run ahead on guessed inputs with world-bound outputs held; enact a local consistent
cut of a branch that fits the real inputs where its vats read them; drop), the world log is the observation of
one run of the multi-vat machine on the inputs that really arrived, interleaved as they arrived; `fork_exact`,
`fork_held_unseen`. It rests on `hrun_project` (the order-preserving cut theorem) and `respell`. Partly guessed
inputs: `vatForkEnact.enact_exact` (a cut fits iff it consumes no bad message; bad = wrong guesses closed under
the outputs made after reading them, across vats), `enact_join` (so a greatest enactable cut). Pending request:
`fork_reply_needs_release` (against a world that only answers requests it has seen, no cut of a branch can
enact the answer to a request the branch still holds; the request must be enacted first) and `slot_once`. The
running thing: the gate resident in `living_prog` holds world effects until ENACT (`living_gate_world`,
`living_gate_silent`, routine), `living_fork_refines`; `deep/fork/demo.sh` forks the living display at a marker
cut while it runs, enacts one copy, and its world log equals the unforked control; the lax gate is the tooth.

Open: (1) the trunk does not run while branches exist (`fs_run`); speculating while the real system moves
needs rebasing branches; (2) merge: `hrun_frame` / `merge_disjoint` drafted, delivery case unproved; a
resident-supplied merge function is prose; (3) counted resources a branch could spend twice (O28); (4) the
front's forwarding of each world message once is trusted transport; (5) `fork.py play` not yet driven by a
person.

## O24. The vat checks replies against a type
Status: open

The vat waits for any bytes. Closing this means: a pending request carries the type of its reply, computed
by the program; verified code in the vat checks each reply and a rejected reply leaves the request pending;
the continuation is safe for every admitted reply (`resume_by_replay` is already stated for replies satisfying
a predicate `P`; today `P` is "any bytes"); and a reply is consumed at most once across crash, replay and fork.

## O25. Residents installed at run time
Status: open

O17 fixes the resident when the vat is built. Closing this means a vat that installs a resident from a
message with `Eval`, holds several, and: installing a second does not change the behaviour of the first; a
resident's behaviour is the vat's tree restricted to its messages. The program is O31's REPL with the
journalling shim in front of its foreign calls; it is not built.

Narrowed, running, not proved (`deep/living/eval`): vat 3 of the living display is CakeML's REPL; source
sent to it as messages is compiled in that process with `Eval` and replaces the counter's turn while the
display runs; a capture restored on another machine compiles it again from the journal. Left: everything
O31 lists for the bytes (they are the release's), a model of the vat's start-up files and of `evat_ffi.c`
so that the replies on restore are the recorded ones, the host construction for a vat whose turn changes
(so `living_capture` covers it), arm8 (CakeML's `Eval` is x64 only), and a theorem relating the source sent
to a HOL function.

## O26. Reordering independent turns
Status: open

Narrowed: in the multi-vat machine, steps of different vats commute (`mstep_comm`, `msteps_slide`,
`vatSys`); with the names removed this is the diamond property of an interleaving. Left: a run is determined
up to such exchanges; a resident that re-orders deliveries refines the machine exactly when it makes only
such exchanges; and, when a program observed two such events in one order, which of its results cannot change
under the other (`order_matters` in `vatWitness` shows some can).

## O27. Changing the past
Status: open

Replace input k of a journal and replay. The turns whose results cannot differ are exactly those that,
transitively, read nothing the changed turn wrote. Needs a notion of what a turn read, which the vat does
not record. Beyond that, the three things one can ask for when the choice of "same time" changes: the same
events, the same rule under the new choice, or every past consistent with what was seen (AMBITION.md idea
5).

## O28. Counted resources and updates across two vats
Status: open

The state worker has permissions with epochs and revocation and no notion of a quantity. Closing this
means: a resource type whose total is unchanged by every step of the specification machine and which a fork
cannot duplicate; and an update spanning two vats that happens in both or neither. This is verified
custodian software inside a trusted cluster, not a replacement for trusting the operator.

## O29. What a run learned by finding nothing
Status: open

A program that looked through a whole collection depends on the collection's membership, not only on the
members it saw. Closing this means the language of O2 records such dependencies and a theorem: a run can be
reused on a changed source exactly when every answer it received, including each "nothing here", is
unchanged. That a run depends only on the answers it received is immediate from determinism and does not
count.

## O30. The machine installs its successor
Status: open

The running system holds the compiler and Candle. It accepts a successor when Candle checks a proof that the
successor refines the same specification, compiles it, hands the images over (O8), and exits. By induction
every generation refines the specification. The logic and the specification stay fixed. First step is the
first step of O10.

## O31. The `Eval` image that runs is not the one the theorems name
Status: open

`deep/vat-eval` kills CakeML's read-eval-print loop with `kill -9` in the middle of a declaration and resumes
it on a second x86-64 machine from the journal of its foreign-call replies alone. The bytes that ran are the
v3400 release `cake.S`, a different compiler commit from the pin; no theorem in this tree names them.
`resume_by_replay_eval` (O18) applies to a program once three facts about it are known: the compiler's
evaluation on it (`compile ... = SOME ...`), `opt_eval_config_wf`, and that it never fails. For the REPL at
the pin these are upstream theorems (`x64BootstrapTheory.compiler64_compiled`, `x64BootstrapProof`), and
upstream's never-fails theorem is stated for an FFI model without the `poll_sigint` call that the REPL makes
(`deep/vat-eval/DEMO.md`).

The pinned bootstrap, which evaluates the compiler on its own translation inside HOL and writes `cake.S`, has
not finished. On a second build box, since withdrawn from this project, the translation chain was built
through `compiler64ProgTheory` (peak 66.8G). The last theory, `x64BootstrapTheory` (the in-logic compilation
itself), was killed at 63G by that box's shared 100G build slice, although the build's own cap was 90G: other
builds in the slice made up the rest. That partial tree is not on a box this project uses, so a further run
starts from the pin on hbox or persvati and needs about 70G to itself; agree it on the bus before starting.
Left after it: build `x64BootstrapProof`, state never-fails
for the FFI the REPL uses, run the demo on the pinned bytes, and put the journalling shim in front of its
foreign calls (O25).

## O32. No Python, and Rust in place of C
Status: open

The owner's rule (2026-11-30): everything is ML (HOL4, CakeML, and the resident language of
`design/LANGUAGE.md` once it runs); a platform affordance that ML cannot reach goes through a small Rust shim.
No Python for prototypes, tools, tests, demos or glue, and no new C.

Debt in the live tree when the rule was stated: 414 Python files, about 59,400 lines (`runtime/` 131 files,
`tests/` 122, `examples/` 94, `calculus/` 38, `candle/` 10, `cake/` 8, `scripts/` 5, `cluster/` 2, and the front
ends `deep/fork/fork.py`, `deep/display` and `deep/screenshot` helpers), and ten C files (the FFI shims
`vat_ffi.c`, `board_ffi.c`, `display_ffi.c`, `ws_ffi.c`, `evat_ffi.c`, `replay_ffi.c`, two `basis_ffi.c`, and the
tools `living_tool.c`, `board_tool.c`).

Closing this means: the demo front ends and the cut, fork and capture tools are residents or CakeML
programs; the FFI shims are Rust; the repository's own gates (`scripts/`) are ML. The authoring prototype
removed from `design/proto` is redone in ML on the display.

Narrowed on 1 December (peer `machine`): the vat, display, worker, board and Eval-vat shims and the tools
`living_tool` and `board_tool` are Rust (`machine/`; the C is in `attic/c`), the demos under `deep/` use no
Python, and the machine of `design/MACHINE.md` exists: the vat link over records of any length, video, input,
clock, sound, store, parameter memory, a network interface and a serial line, each with a reference model and
a fault test. Left in C: `deep/vat-eval/replay_ffi.c` and CakeML's own `basis_ffi.c`, both for the x86-64 Linux
`Eval` images. Queued for the build boxes: link and run the Eval vat on `machine/link/evat`; build `machine/` on
Linux and x86-64; write the HOL oracle definitions of MACHINE.md as a theory and restate `vatCluster.cstep`'s
transport hypotheses against them; the cut as a CakeML program on the store device (T-CUT). Not done by
anyone: the 414 Python files' replacements, the gates in ML.


## O33. The living desktop: what is left (peer `join`, 2026-12-01)

`desk/run.sh` gives the desktop in a window with real backs, a second vat, code upgraded on a back and
kill -9 resume (desk/README.md, "LIVE"). Open: (a) scrub-to-past, moments, forks with viewports, keep and
drop, envelopes at the gate are written in `desk/res/living.res` and wait for the kernel changes `meta`
agreed (views pass in a branch; early records kept; `Ctl.revoke`; `Ctl.held` with destinations): rebuild,
then test each with `resboot sim` and under `g3 run`; (b) cutting a wire; (c) resume on a second machine;
(d) a fork's process is never retired if its answer does not come; (e) no fault test for system ops 2, 3
(VIEWPORT, RETIRE) or for the launcher's restart of a vat whose console changes; (f) replaying a long
journal at start is linear in its length (no snapshot base for vat 0).

## O34. Netstore: interlinked logs and capabilities across machines (peer `netstore`, 2026-12-01)

Design and exact status: `design/NETSTORE.md` (section 10). Runs: the log device (port 10), the
replicator between two machine directories under kills, partitions and a forging wire
(`make -C netstore two`), the unit tests (`make -C netstore check`). Built in HOL: nsHash, nsLog,
nsSync, nsGate. Open, in order:

1. `netstore/hol/nsProofScript.sml` does not build (stopped at `chain_append`); nothing in it is
   checked. Build it (hbox lane `liml-netstore`, `work/deep` linked to `liml-shot`'s built vat
   base), then replace the five `cheat`s.
2. Res vats across two machines: never run. Needs the launcher to place vats (`g3 run` starts a
   process for every vat a spool names; a `G3_HOSTS` filter is not written).
3. A writer that lost a journal suffix its peers hold must recover it before its vat runs: not
   built. Until then it forks itself, which is detected and frozen, not repaired.
4. Truncation: the rules are functions nobody calls; the log format has no base offset.
   Snapshots are a record type only. Segments are written and never read back by the program.
5. Restore of a received cut as a branch: needs `meta`'s naming of forked vats (unanswered).
6. The gate: tables and handoff are functions with tests; no resident translates Res values;
   pipelining and `after (vat, index)` are design only; nothing is encrypted.
7. `design/MACHINE.md` lacks the log device's section (it is NETSTORE.md section 8) and the fix
   to `Log::open` (a torn header is a cut-short creation).
8. The replicator is a process outside the image: it cannot be opened from inside.
