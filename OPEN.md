# Open

The hard things between today's tree and what the machine is for ([AMBITION.md](AMBITION.md)). A piece of
work counts if it closes or narrows an item here. A report of progress that closes none says why.

Rules of this file. `scripts/doc_checks.py` requires each item heading to be `## O<n>. <title>` followed by
`Status: open` or `Status: closed by <commit or file>`. Numbers are never reused and closed items are not
deleted. An item is closed by a theorem or a measurement a reader can check, named on the status line.
"Narrowed" notes say what was proved and what is left; the status stays open until nothing is left. The
steward keeps the order; whoever does the work edits the item (lock the file on the bus first).

Before stating a theorem for an item, apply the four tests in AMBITION.md: not a textbook fact with the names
removed; not an unfolding of a definition written for it; about code that runs; replacing the proved check
by "accept" changes a demonstration.

# Order

Most important first. "Owner" is the peer working on it now; "none" means nobody is.

| # | Item | Owner | Why here |
|---|---|---|---|
| 1 | O17 One vat, one protocol | worker | Everything below should land on one journalled vat. Two exist. |
| 2 | O18 `Eval` at the interaction-tree level | eval, eval-compile | Installing residents and running Candle both need it. |
| 3 | O19 The vat program never reaches a type error; the node theorem at machine level | eval-safe | The two hypotheses left under resume and crash refinement. |
| 4 | O9 More than one vat | shot | The specification machine every multi-vat claim is stated against. |
| 5 | O20 Cuts: save and restore several vats | shot | The screenshot theorem. |
| 6 | O21 A display in verified code | compositor | The thing to take a screenshot of. |
| 7 | O8 Save a running heap | none | Without it every resume and fork replays the whole journal. |
| 8 | O2 One typed language with requests, compiled to the vat | none | "Programs as queries"; also what residents are written in. |
| 9 | O11 New cases while a program waits | none | The founding question, restated about a running continuation. |
| 10 | O22 Outputs exactly once | none | Needed before any effect on the outside world is trusted. |
| 11 | O23 Fork with outputs held back, and choosing one | none | Speculation; also the rule for which copy may act. |
| 12 | O24 The vat checks replies against a type | none | The first real guarded hole. Follows O19. |
| 13 | O10 Theorems as values | none | Blocked on O18 and O9. |
| 14 | O25 Residents installed at run time | none | Follows O17 and O18. |
| 15 | O26 Reordering independent turns | none | Refoliation. Follows O9. |
| 16 | O12 Membranes, merge and cull | none | Needs a definition before any proof. |
| 17 | O27 Changing the past | none | Needs a notion of what a turn read. |
| 18 | O28 Counted resources and updates across two vats | none | "Replacing contract systems". |
| 19 | O29 What a run learned by finding nothing | none | Follows O2. |
| 20 | O30 The machine installs its successor | none | Last. |

Left from the first run, to be finished or retired, in no order: O1, O3, O4, O5, O6, O7, O13, O14, O15, O16.

# Items

## O1. A normalizer and a checker for a dependent language on real syntax
Status: open

The normalizer (`cubical/PureLambda*`) is for simply typed terms. `cubical/GenerativeNormalCheck.agda`
decides typing only for terms already in normal form, in a system where a type can mention a term in one
constructor. `cubical/ReflectedCalculus.agda` is a dependent syntax with no normalizer. Closing this means:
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

Narrowed: for the state worker, `main_whole_prog_spec` covers parser, loop and step function, and
`liveState_x64_replies` / `liveState_arm8_replies` (`worker/`) apply CakeML's compiler theorem to the machine
code that ships. Left: the eleven stateless workers still use an unverified input harness and a release
compiler binary. They should move onto the one vat (O17) or be retired, not each get this treatment.

## O6. State lives in Python
Status: open

Narrowed: the binding table, permission table and custody records of the interaction graph are in the state
worker, with `ws_threading` (any call sequence folds the HOL step functions). Left, listed in
`worker/TRUST-PYTHON.md`: scheduling and fan-out, output ports, node functions, snapshots, and everything in
`runtime/membrane_*.py`, the stores and the cluster host. The worker's own state is not journalled (O17).

## O7. Agda and HOL say nothing to each other
Status: open

Two Agda modules contain hand-written copies of the first-order calculus; nothing checks them against HOL.
Nothing in Agda is compiled or extracted; Python runs the Agda type checker and forwards the numbers it
prints. Closing this means a mechanical export with a check, or the Agda side is retired to the attic as
description. Nothing new should be proved in Agda about a language the machine does not run.

## O8. Save a running heap
Status: open

Narrowed: a vat whose state is a function value is killed and resumed on another machine and another
instruction set by replaying its journal (`deep/vat/DEMO.md`); `resume_by_replay`
(`deep/hol/t1/resumeReplayScript.sml`) is the theorem for programs without `Eval`, and
`resume_image_is_state` says the state reached is a concrete small-step state (store, stamps, environment,
continuation stack). Left, and it is the real item: write that state to bytes and read it back. `capture` at
a point where the program waits for input, `restore` on a machine with the same compiled code, and the
theorem that the restored machine's remaining tree is the original's (up to stopping for lack of memory).
First step: at CakeML's `dataLang` level, where a copying collector with a byte buffer as its to-space is
the marshaller; then lift through `data_to_word`. Until this exists, resume and fork cost a replay of the
whole journal.

## O9. More than one vat
Status: open

Narrowed: one node with a journal that may crash at any step refines one sequential run
(`crash_refinement`, `vat_prog_crash_refinement`, `deep/hol/node/`), at the level of the source tree. The
specification machine for several vats exchanging messages is built (`deep/screenshot/hol/sys/vatSysScript.sml`),
and a cluster of journalling nodes that crash at any step, with a spool transport that drops a repeated emit
by sender and index and delivers in any order, refines it and is refined by it (`cluster_refines`,
`cluster_step`, `cluster_complete`, `deep/screenshot/hol/sys/vatClusterScript.sml`). Left: a network that
drops (the spool is a durable queue in the model); the trusted C transport is the model only by reading;
moving a vat between nodes while messages are in flight; every message to a live vat is eventually delivered
under a fairness assumption; the machine-level statement. The journal write is atomic in the model and a torn
record is handled only in C.

## O10. Theorems as values
Status: open

Candle runs as a separate process on restatements of eleven lemmas. No theorem of this tree has been
checked by Candle, and no theorem is a value held by a running program. Closing this means: marshal and
unmarshal of theorem values inside the Candle kernel with the kernel invariant preserved; that invariant
monotone when definitions are added; one cluster-wide list of definitions; and, for every run of the
cluster, every theorem any node prints is valid. First step that needs nothing else: get the definition of
the specification machine of O9 into Candle, so that a statement about the machine exists inside it.
Blocked on O18 (Candle's top level uses `Eval`) and O9.

## O11. New cases while a program waits
Status: open

The founding question was "which predicates survive when the fibre grows". Asked about predicates it has a
textbook answer, and the four facts proved in the first run are that answer and its relatives. The statement
with content is about a continuation: a CakeML resident is waiting for a reply of a datatype; the datatype
gains constructors (or the reply passes through an adapter from a new type); after the upgrade the
continuation behaves exactly as before on old replies, all stored values and pending continuations are
still well typed, and the replies that need new code are exactly the new constructors (those the adapter
rejects). The upgrade is one step of the specification machine. Start from upstream's `repl_types`.

## O12. Membranes, merge and cull have no definition
Status: open

`runtime/membrane_*.py` is about 1,400 lines of feeds, custody and returns. The HOL side is a lemma that
filtering a sequence by a range gives a sorted list. Closing this starts with definitions, reviewed before
any proof: a membrane as a boundary with an interposition law (every message crossing it is seen by it, and
withdrawing it cuts every path); merge as either a declared three-way function on data or the replay of a
fork's inputs on the trunk (pick one, AMBITION.md idea 3); cull as a restriction with the theorem that the
recipient's behaviour depends only on what was sent.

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
only in their own documents.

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
Status: open

There are two long-lived programs with state: the deep vat (`deep/hol/vat/vatProgScript.sml`: journalled,
four foreign calls, one built-in resident, theorems on its interaction tree) and the state worker
(`worker/`: standard input and output, not journalled, theorems through `whole_prog_spec`, which cannot say
that reply k is written before request k+1 is read). Closing this means one generic vat program that takes
any pure step function with a translator certificate as its resident, with one theorem: its tree has the
journalling shape, and turn n emits what the step function returns on input n. Then the state worker's
`ws_step` and the display's turn function are residents by instantiation, and the standard-input twin is
deleted. Records wider than 64 bytes are part of this.

## O18. `Eval` at the interaction-tree level
Status: open

Upstream's interaction-tree semantics has no `Eval` case and its compiler theorem assumes there is none.
Narrowed (`deep/hol/eval`, recorded as proved in its `STATUS.md`): `evaluate` is continuous in a list of
replies, through `Eval` (`evaluate_lext`), and `semantics_prog` does not change when unreached replies are
appended (`semantics_prog_lext`). Left: the three-clause characterisation of the tree built from the
big-step semantics; agreement with upstream's tree when there is no `Eval`; the compiler theorem for that
tree; then `resume_by_replay` for programs with `Eval`. Upstream supports `Eval` on x64 only.

## O19. The two hypotheses under resume and crash refinement
Status: open

(a) `safe_itree` for the vat program (it never reaches a type error) is assumed. `vat_prog_infers` proves
the type inferencer accepts it; the step through inference soundness and type soundness is left. (b) The
node theorem runs the source tree; the node that runs the machine tree is not connected to it, and
`vat_resume` assumes the relation between live and replayed answers instead of deriving it from the journal.
(c) Nothing bounds memory: either machine may stop with `OutOfMemory` at any point, including during replay.
Narrowing (c) needs `is_safe_for_space` for the vat program or a heap budget carried in the image.

## O20. Cuts: save and restore several vats
Status: open

For a set of vats behind one interface: a restore from saves that form a cut gives the joint state at that
cut; saves that do not form a cut correspond to no state the system was in; a restore whose references to
other vats point at the live ones behaves as the original paused since the save. And the negative half,
about a real interface program: two states that draw the same pixels and answer the next click differently,
so that the theorem says what a save must hold beyond the picture.

Narrowed (`deep/screenshot/`, see its `README.md` and `OPEN.md`): `cut_reachable` and `cut_inconsistent`
(a consistent cut of a run restores to a state of the system from which the actual state is reachable; an
inconsistent one restores to no state), instantiated for the running three-vat board (`board_live_restore`);
`same_pixels_different_click` for that program; counterexamples to four natural claims (`vatWitness`); a
capture taken on one machine with messages in flight and restored on a second and on another instruction
set (`deep/screenshot/board/DEMO.md`). Left: a restore of some vats with the others left live; taking a cut
without stopping the vats; the same for the display of O21; the machine-level statement.

## O21. A display in verified code
Status: open

Narrowed. `deep/display` runs: a compositor as a resident of the one vat (`display_prog`, compiled in the
logic for x64 and arm8), with clicks, keys, a click that rewires a surface to another resident, revocation,
moving and raising, and kill and resume across machines (`deep/display/README.md`). Proved about that
program (`display_vat_frame`, `display_arm8_x64_resume` and the theorems of `deep/hol/display`): after any
journal the frame is the painter's composition of the scene; a press reaches exactly the unrevoked peer of
the surface visible at that cell; redraw by damage equals full redraw; an update from before a rewire is
refused for ever; a revoked resident is sent nothing and is not stepped.

Still open, hardest first:

1. **Residents are inside the compositor.** The four residents are data in the compositor's state
   (`res_step`). The message formats for residents in other vats exist (`enc_ev`, record kinds 2 and 4) and
   deliveries to an unknown id are emitted, but nothing is proved or run with a second vat. Closing it means
   the display is the panel of `deep/screenshot`'s board, and a capture at a consistent cut restores screen
   and routing (O20).
2. **The frame is the wires, not the residents.** `compose` draws each wire's last admitted view. "The frame
   equals drawing every resident's state from scratch" needs: every surface whose peer is an unrevoked
   built-in resident shows `res_view` of that resident's state at the end of a turn. Not proved; it is false
   while a resident is revoked, which is the intended meaning of revocation.
3. **Culling.** Every surface is composited and no resident is asked for a view except at attach (kind 5).
   Wanted: only residents with a visible cell are asked, with a theorem that the frame is the same.
   `damage` already gives the rectangles; `visible` gives the predicate.
4. **The board is not the worker's.** The wire is `interactionNet`'s `icell`, admitted by `ireceive` and
   reinstalled by `iinstall` directly. It is not `ws_step`, so the worker's `wire_*` theorems and its
   snapshot do not cover it; `rewired_route_never_reappears` and `revoked_stays_silent` are proved here
   instead. One board, not two (O17).
5. **The terminal is a model.** `screen_follows` is about a grid applying cell writes. That the bytes of
   `render_op` make a terminal do those writes is trusted. A byte-level terminal model with
   `term (render ops) = FOLDL put` would move the trust to three escape sequences.
6. **Only a terminal.** No framebuffer, image file or browser canvas. Cells are a glyph and a colour.
7. **Views are one row per update message** (60 payload bytes), and a pointer event is one message of 8
   bytes. Larger views need chunking or a wider record.
8. Fuel: `drain` makes at most 64 deliveries per input event and leaves the rest pending. No theorem says
   the pending queue empties.

## O22. Outputs exactly once
Status: open

A resumed vat repeats the outputs of the turns it replays, and an input received but not yet journalled is
lost with the machine. Closing this means: the journal record is durable before the output is released;
after a crash between the two the output is released again with the same turn number; and, with a receiver
that discards repeated turn numbers stated as a hypothesis, the outside world sees each output once. A torn
journal record is part of the model, not only of the C.

## O23. Fork with outputs held back, and choosing one
Status: open

Nothing forks. Closing this means: a fork is a copy whose outputs are held back and whose inputs may be
guesses; choosing a fork against the real inputs succeeds exactly when its guesses match the inputs it
consumed; the outputs then released are those of one unforked run. Also the rule for a request that was
pending at the fork: which copies may receive its answer. Hard cases: inputs partly guessed and partly real;
forks that exchanged messages. Cheap only after O8.

## O24. The vat checks replies against a type
Status: open

The vat waits for any bytes. Closing this means: a pending request carries the type of its reply, computed
by the program; verified code in the vat checks each reply and a rejected reply leaves the request pending;
the continuation is safe for every admitted reply (this is O19(a) with a real predicate); and a reply is
consumed at most once across crash, replay and fork.

## O25. Residents installed at run time
Status: open

O17 fixes the resident when the vat is built. Closing this means a vat that installs a resident from a
message with `Eval`, holds several, and: installing a second does not change the behaviour of the first; a
resident's behaviour is the vat's tree restricted to its messages. Needs O18.

## O26. Reordering independent turns
Status: open

In the multi-vat machine, steps of different vats that do not consume the same message commute, so a run is
determined up to exchanging them; and a resident that re-orders deliveries refines the machine exactly when
it makes only such exchanges. Then: when a program observed two such events in one order, which of its
results cannot change under the other.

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
