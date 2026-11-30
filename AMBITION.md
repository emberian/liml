# What this machine is for

Take a screenshot of a running computer and the picture is dead: you cannot click it, and whatever was
running behind it is gone. Live Image ML is an attempt to build a computer where that is not so. You save
a running program (its data, its code, and what it was about to do), send the save to someone, and they open
it and keep using it. The original may keep running, or may be switched off. Both copies may be changed and
later reconciled. Every step is backed by a machine-checked theorem about the code that actually runs, on top
of HOL4, CakeML and Candle, in the way a Lisp machine was built on Lisp: the system is written in, inspected
from, and changed by the language it runs.

"Distributed" here means several machines that trust each other (one owner's cluster). There is no
cryptography and no defence against a malicious machine. That was the owner's choice and it stands.

This file lists the ideas in the design papers, each stated as something a running machine can do, with what
exists in the tree today, the theorem that would make it real, and what has not been started. It is the
reference for deciding whether a piece of work is on the path. [OPEN.md](OPEN.md) is the same content as an
ordered list of things to do.

The design papers are kept outside the repository. Their titles: *Implementing the semantic computer*,
*Computers for worlds that have no names yet*, *A civilization of executable views*, *Growing fibers and
living membranes*, *Programs on alternate pasts*, *Which continuations survive two clock changes?*, *What a
polis can ask of a possible future*, *A foundation for dynamic HoTT*, *time travel in HoTT* (a reconstruction
of someone else's slides) and *Reading the projection*, plus *The resident calculus* and six notes written
during the first run.

## Words

The papers and the first run used a private vocabulary. The first run proved textbook facts under these names
for a night without anyone noticing, so each word gets one plain meaning here and is then used only with that
meaning.

| Word | Plain meaning |
|---|---|
| image | Everything about one running program at a moment when it is waiting for input: its heap, its code, and the stack of what it will do next. |
| vat | One running program with its own heap that takes one message at a time and finishes handling it before taking the next. |
| resident | Code loaded into a running vat, together with the data it owns and the messages it accepts. |
| journal | The inputs a vat has received, in order, on disk. |
| turn | What a vat does between taking one message and asking for the next. |
| screenshot | A saved image that another person can open and continue. |
| cut | A set of events, across several vats, that contains everything that happened before anything in it. |
| fiber | All the things that share one name or one visible reading: all copies of a ship with the same name, all the replies a request might receive. "The fiber grows" means a case appears that the waiting code was not written for. |
| chronoport | From the game Achron: a unit sent to an earlier time, so that two copies share a name. Here: a branch started from an earlier point of a journal, alongside the original. |
| foliation | A choice of how to line up events that did not affect each other into one sequence of "nows". Refoliation is choosing a different line-up. |
| guarded hole | A typed blank in a running program that someone else may fill later, under stated conditions. |
| zkawait | Waiting on such a blank when the filler must also supply a proof. The "zk" is inherited from the Mina proof system; in a trusted cluster nothing is zero-knowledge. |
| membrane | A boundary around part of a system that decides what crosses it in each direction and can be withdrawn. |
| frustum cull | Sending only what one viewer can see or reach. |
| grant, receipt | A permission to do something; a record that something was done. |

Two words are avoided from here on because they carried no fixed meaning: "warrant" and "chart".

## The test for any result

A result counts if all four hold.

1. With the project's names replaced by `f`, `x`, `S`, it is not a fact from a textbook.
2. It does not hold by unfolding a definition written for the purpose.
3. It is about code that runs: upstream CakeML's semantics of a program in this tree, or the machine code
   the verified compiler produced for it.
4. Replacing the proved check by "accept" changes what a demonstration prints.

The history of how the first run failed these is in [LEDGER.md](LEDGER.md).

---

## 1. Living screenshots

**The capability.** A person looking at a running interface saves it. The save contains the programs behind
the interface, including functions held as values, shared mutable data and requests that have not been
answered. Someone else opens the save on another machine and clicks. The interface responds as the original
would have.

**Exists today.**
- One kind of program, the vat (`host_prog`, `deep/hol/host`): any pure HOL turn function the translator
  accepts, behind a journalling shim, with the theorem that its tree journals every input before acting and
  emits the function folded over the journal. Every vat in the tree is killed and resumed on another machine
  and instruction set from its journal, and `vat_x64_arm8_resume` and its instances say why with only the
  loader and machine configuration assumed.
- A display you can click (idea 8), which is such a vat, killed and resumed across machines with the same
  screen, wiring and counts (`deep/display`).
- Several vats: a specification machine (`vatSys`), the theorem that crashing journalling nodes with a
  deduplicating spool transport have exactly its runs (`vatCluster`), and cuts: a capture of journals and
  spools that is a consistent cut restores to a state the system can reach, an inconsistent one to none
  (`cut_reachable`, `cut_inconsistent`; Chandy-Lamport with the names removed). Instantiated for a running
  three-process board, captured with messages in flight and restored live on a second machine and on arm64,
  with a frozen restore beside it (`deep/screenshot/board/DEMO.md`).
- The negative half, as theorems about that board: two states with the same pixels where the same click goes
  to different vats (`same_pixels_different_click`); the journals as ordered lists determine the state
  (`logs_determine`); and counterexamples to four natural claims about captures (`vatWitness`, listed in
  `deep/screenshot/README.md`).

This is resume and capture by replay, not a screenshot of a heap. Every restore replays whole journals;
nothing saves a heap. The board is stopped before it is captured; nothing takes a cut while the vats run.
The display's residents are data inside the compositor, so the cut theorems are not yet about the interface a
person uses.

**The theorem that would make it real.** For a set of vats behind one interface, saved at a cut taken while
they run: `restore (capture s)` has the same remaining behaviour as `s` (bisimilar machine-level trees,
allowing the target to stop for lack of memory), where `capture` writes the reachable heap, code and stack to
bytes and `restore` may be on a different instruction set; and a restore of some vats with the others left
live behaves as the original paused since the save.

**Not started.** Capture of a heap (OPEN.md O8). A cut taken live (O20). Residents of the display as vats of
their own (O21).

**Where the papers are loose.** "Screenshot" means three different things in them: a frozen copy, a copy
whose references to other vats still point at the live ones, and a form with some values replaced by blanks
for the recipient to fill. They are different operations with different theorems and should never be
proved as one. The papers also lean on receipts and signatures from the owner's earlier systems; in a
trusted cluster "evidence that X happened" reduces to "vat V's journal, at position n, says X".

## 2. Residents and vats

**The capability.** A vat runs for months. Residents are installed into it while it runs, hold state, send
each other messages, are replaced by new versions without losing what they were waiting for, and move to
another vat.

**Exists today.**
- One vat program (`host_prog`) hosting a translated turn function, and three residents on it: the display,
  the state worker and the board. The first vat (`deep/hol/vat/vatProgScript.sml`) has the same shim and a
  resident whose state is a closure.
- The state worker (`worker/`) is a vat: its tree is the journalling vat of the translated worker
  (`ws_vat_host_tree`), it emits exactly the step function's replies however requests are cut into records
  (`ws_vat_serves`), and the machine code does that or stops early (`ws_vat_x64_serves`). Its own snapshot
  request restores the abstract state (`ws_resume_exact`).
- `Eval` at the interaction-tree level: an interaction tree for programs with `Eval`, the compiler theorem for
  it and resume by replay (`resume_by_replay_eval`, `deep/hol/evalc`). The CakeML REPL is killed and resumed
  by replay (`deep/vat-eval`), but the bytes that run are the release binary; the pinned in-logic bootstrap
  has not finished (OPEN.md O31).
- Eleven older "workers" are pure functions from a list of numbers to a list of numbers, started fresh per
  call by Python, which holds all the state. They are not vats.

**The theorem that would make it real.** Residents are CakeML declarations installed with `Eval`, so the vat
with `Eval` in it is the REPL with the journalling shim in front of its foreign calls. Then: the behaviour of
one resident is the vat's tree restricted to its messages, and installing a second resident does not change
the first's. Then upgrade: replacing a resident's code with pending requests keeps each waiting
continuation exactly on the replies it was written for.

**Not started.** Installing anything at run time in a vat. Moving one resident rather than a whole vat.
Upgrade is being started (OPEN.md O11); the only theorem so far, `upgrade_then_cut`, is for a new program
that replays the old journal, and holds by definition.

**Where the papers are loose.** They never say what a resident is made of. The working definition is the one
above. The Agda "resident language" of the first run indexes each term by its own meaning and is not a
language (LEDGER.md).

## 3. Fork, merge and frustum-cull, from inside

**The capability.** A resident can ask its vat to fork (two copies continue from the same state), to merge a
fork back (changes from both sides combined, conflicts shown, permissions checked as they stand now, not as
they stood at the fork), and to cull (hand someone only what they are allowed to see, and know when a later
change means the culled copy is out of date).

**Exists today.** A fork in the weakest sense: two machines started from the same journal both continue the
same tree (every resume demonstration does this; the worker's snapshot answer loaded into a second fresh
worker is the same thing for its data). Both then repeat the first machine's outputs; there is no rule for
which copy may act on the outside world. Merge and cull exist only as Python scenarios
(`runtime/membrane_*.py`, about 1,400 lines) with no definition of what they must satisfy.

**The theorems that would make it real.**
- Fork: forked copies run with their outputs held back; at most one is chosen; the outside world sees
  exactly what one unforked run would have produced (see idea 10).
- Things that must not be copied: a permission that may be used once is used at most once across all forks.
  This needs a model of such permissions in the vat; the state worker's epochs are the nearest thing.
- Merge: see below for what it can mean. For data with a declared three-way merge function, merging and
  then culling to a fixed set of fields equals culling all three inputs and then merging. The papers note
  this is pointwise and easy. The hard case is when what is visible changed between the fork and the merge,
  so that "not sent" and "deleted" must be told apart.
- Cull: the recipient's behaviour depends only on the part sent (a non-interference theorem about the
  running interface), and a test, computable from the culled copy alone, for whether a newly created object
  can change what the viewer sees.

**Not started.** All of it, in the tree that runs. A definition of membrane.

**Where the papers are loose or wrong.** There is no general merge of two running programs: two function
values have no combination. The papers' own merges are all of plain data (fields of a record, a document).
Two definite meanings are available and the project must pick: merge is defined only for data whose type
declares a merge function; or merge is "feed the fork's inputs to the trunk", which is well defined because
vats are deterministic, and whose question is which of the fork's inputs still make sense. "Equal standing
for the recipient of a fork" is a policy, not a theorem.

## 4. Programs as queries over environments

**The capability.** A program is written as questions put to named sources (other vats, at stated points of
their journals). Each answer arrives with what stands behind it: who answered, from which point. The type of
a later question can depend on an earlier answer. The same program can be run against a different source or
a different moment, and the machine knows which earlier answers can be reused and which must be asked again.
The answers and their backing are values the program can inspect and pass on.

**Exists today.** A first-order calculus (`rc_term`, `hol/residentCalculusScript.sml`: numbers, addition,
`let`, and types that name a row of a fact table) with a checker and evaluator that run in a worker, and the
theorem that a checked term of such a type evaluates to a listed fact
(`rc_checker_cites_admitted_fact`). It has no functions, no recursion and no way to ask anything. The
asking is done by Python (`runtime/environment_*.py`).

**The theorem that would make it real.** One language with functions, data types and a request construct
whose reply type depends on the request, with: a type checker that runs in the vat; a compiler to CakeML;
and a theorem relating the source semantics, as an interaction tree over the request signature, to the
compiled program's tree. On top of that, two results that are about the subject: a run depends only on the
answers it asked for *including* what it learned by finding nothing (a program that looked through a whole
collection depends on the collection's membership, not only on the members it saw), and two requests may be
reordered exactly when a stated independence condition holds.

**Not started.** The language. Nobody owns it.

**Where the papers are loose.** "Contextuality propagating from the environment into the logic, being
excreted as actual proof objects" has no definite statement in any paper. The definite content is: answers
carry provenance, and provenance is data. For queries without negation that is the provenance-semiring
theory of Green, Karvounarakis and Tannen; "a fleet strategy is a join of tables" is the acyclic-join theory
of Beeri and others. Both are textbook and must not be re-proved under local names. That a run depends only
on the answers it received is immediate from determinism. The parts that are not textbook are the dependency
on absence and the compiler.

## 5. Growing fibers and refoliation: time travel that is more than migration

Three capabilities share this heading.

**(a) New cases while waiting.** A program is suspended waiting for a reply. Meanwhile the set of possible
replies grows: a new constructor, a new member of a collection the program quantified over, a second copy of
something it named. The machine works out exactly which replies the old continuation still handles and what
is owed for the new ones, and the program continues without starting again.

**(b) A different order.** Events on different vats that did not affect one another have no order. A
program that saw them in one order can be shown them in another. The machine knows when that cannot change
the result and, when it can, shows the difference.

**(c) Changing the past.** Start a branch from an earlier point, change something, and carry the consequences
forward. This is more than migrating data to a new format: the program is applied again along the structure
of the history. The papers' sharpest example: two sensors read a field at "the same time". Under a different
choice of what "same time" means there are three distinct things to ask for: the same two events as before;
the same rule ("read both now") under the new clock, which reads different events; or every past consistent
with what was seen. A machine that offers only the first has offered migration.

**Exists today.** For (a): four facts under local names, none about a running program (LEDGER.md): a function
factors through a map exactly when it is constant on the map's fibers; a function respecting a relation
respects its equivalence closure; the dependent universal property of a pushout; the double cover of the
circle has no section. For (b): in the multi-vat machine, steps of different vats commute
(`mstep_comm`), and `order_matters` shows a system where the order of consumption changes the result; no
theorem yet says which results cannot change. For (c): resuming from a prefix of a journal is a branch from the
past, covered by `resume_by_replay`; nothing covers a changed past.

**The theorems that would make it real.**
- (a) For a CakeML resident waiting on a reply of a datatype that is then extended: the upgraded
  continuation behaves as the old one on old constructors, and the set of replies needing new code is
  exactly the new constructors. With a general adapter between reply types, exactly those the adapter
  rejects. CakeML gives a redefined datatype a fresh stamp, so the old closure cannot be applied to a new
  value at all without an adapter: the obligation is forced by the language.
- (b) In the multi-vat machine, steps of different vats that do not consume the same message commute, so
  every run is determined up to such exchanges; and a resident that re-orders deliveries refines the
  specification exactly when it only makes such exchanges.
- (c) After changing input k of a journal, the turns whose results cannot differ are exactly those that
  (transitively) read nothing the changed turn wrote. Stating this needs a notion of what a turn read.

**Not started.** All three, about running code.

**Where the papers are loose or wrong.**
- The founding question, "which predicates survive when the fiber grows", has a textbook answer when asked
  about predicates, and the papers give it correctly (quantifying commutes with the change exactly when the
  old fiber covers the new one). The first run's headline results were that answer and its relatives,
  re-proved under new names. The question with content is
  about programs and their evidence: one computed answer may have to serve several cases at once, and a
  continuation written before a case existed.
- "DHoTT" was read as "dynamic logic plus homotopy type theory". The cited paper (Poernomo) is about meaning
  drift in conversations. The papers adapt its "carry" construction, which is the homotopy fiber of a map.
- Every example in the papers where a path between two equal things is observable is a swap of two items or
  a count of turns round a loop. A table of permutations handles both. No example yet needs univalence in
  the language the machine runs, and no mechanized normalization proof for a cubical type theory exists to
  run. Homotopy type theory is, so far, a language for describing the machine, not part of it.
- The slides' reading of "earlier in the context" as "earlier in time" is a metaphor; the companion note
  says so.

## 6. Guarded holes and await-on-proof

**The capability.** A running program contains a blank: "I need a value `x` and a proof that `R` holds of
`x` here". The program parks. The blank survives restarts and moves, can be handed to someone else, and is
filled once. When it is filled, the proof is checked against the state as it is then, and if the state has
moved on the blank stays open with the updated requirement. Giving up, timing out and getting a deposit back
are explicit outcomes. Nobody is promised that an answer ever comes.

**Exists today.** The deep vat blocked in `recv` is a blank in the weakest sense: it waits for any bytes,
and the journal makes the wait survive a crash. There is no type, no proof and no check. `resume_by_replay`
is stated for replies satisfying a predicate `P`, with the program safe for all such replies
(`safe_itree`). The Python prototype
(`runtime/guarded_holes.py`) ran Candle as a separate process on hand-written restatements.

**The theorem that would make it real.** In order: (i) `safe_itree` for the vat program with `P` a real
reply type, so that "the continuation is safe for every admitted reply" is a theorem about this program;
(ii) the vat checks each reply against the type the pending request computed, with verified code, and a
rejected reply leaves the blank open; (iii) a fill is consumed at most once across crash, replay and fork;
(iv) the proof is a Candle theorem (idea 7).

**Not started.** (ii) to (iv). (i) is done for `P` = any bytes: `infers_safe_itree` (`deep/hol/safe`) gives
`safe_itree` for every program the inferencer accepts, so the hypothesis is discharged for every vat in the
tree. With a real reply type it is OPEN.md O24.

**Where the papers are loose.** With no cryptography, "zkawait" is "await a checked statement". What the
papers take from Mina is the pattern of recording a request in one transaction and consuming its answer in a
later one. The offers with reserved budgets need a model of counted resources that the tree does not have.

## 7. Theorems as values, via Candle

**The capability.** A resident proves a theorem with Candle (HOL Light running on CakeML) and holds it as
an ordinary value. It decides things from it. It sends it to another vat, which uses it without checking it
again because the cluster as a whole maintains the invariant that every theorem value anywhere is valid; or
checks it again, in a mode that trusts nothing. What a vat prints as a theorem is one.

**Exists today.** Nothing that runs. `candle/` holds two HOL Light scripts restating early lemmas and Python
that drives a separate Candle process. No theorem of this tree has been checked by Candle, and no theorem is
a value in a running program.

**The theorem that would make it real.** Upstream proves `candle_soundness` for one process. Wanted: for
every run of the cluster and every node, every printed theorem is valid, and every node's list of
definitions is a prefix of one cluster-wide list. That needs: a marshal and an unmarshal for theorem values
inside the Candle kernel, proved to keep the kernel's invariant; that invariant shown monotone when
definitions are added; and a rule that a theorem waits at the receiver until the receiver has the
definitions it depends on.

**Not started.** All of it. `Eval` at the interaction-tree level and the multi-vat machine, which it needed,
now exist; Candle's top level is the CakeML read-eval-print loop, so it waits on that program being under its
theorem (OPEN.md O31).

**Where the papers are loose.** They speak of "evidence under a profile" with keys and committees. In a
trusted cluster that is replaced by this. Their warning is right and applies: a theorem is only worth
carrying if its statement is about the machine, so the first statement to get into Candle is the definition
of the specification machine itself.

## 8. Spatial user interfaces

**The capability.** A display you can click. Residents draw into regions. A compositor, itself a verified
program on the vat, combines them, sends each click to the resident under the pointer, and repaints only
what changed. Because the interface is made of residents, it can be saved, forked, culled to what is in view
and restored like anything else.

**Exists today.** `deep/display`: a compositor that is a vat, in a terminal. Surfaces owned by residents,
composited by the painter's algorithm, hit-tested, redrawn by damage; clicks, keys, a click that rewires a
surface to another resident, revocation, dragging and raising. Proved about the compiled program: the frame is
the composition of the scene after any journal, incremental redraw equals full redraw, a press goes exactly
to the unrevoked peer of the visible surface, a rewired route never comes back, a revoked resident is sent
nothing (`deep/display/README.md`).

**The theorem that would make it real.** Still: the frame equals drawing every resident's current state from
scratch (today it is drawing every wire's last admitted view, which differs exactly while a resident is
revoked), with residents as vats of their own; culling with the theorem that the frame is unchanged; then
idea 1 applied to it.

**Not started.** Residents outside the compositor (OPEN.md O21, being started), culling, anything but a
terminal.

**Where the papers are loose.** "Spatial" ranges from augmented reality in a novel to a canvas with pan and
zoom. "First-class many things" (channels, wires, protocols as values) has no list. The polynomial-functor
account of wiring in the notes is a description of interfaces, not a machine.

## 9. Replacing contract systems

**The capability.** What a smart-contract platform is used for: state that several parties rely on,
conditional updates that happen entirely or not at all, deposits held until a condition is met, and a
history anyone entitled can audit. Here it is provided by verified programs in a trusted cluster rather than
by consensus and cryptography.

**Exists today.** In the state worker: permissions with epochs and revocation, with theorems on the reply
bytes that a replaced binding never reappears, a revoked permission never comes back and a write needs a
grant that was made, after any later calls and across a snapshot (`wire_revoked_token_never_resurrects`,
`wire_revocation_survives_resume` and others), carried to machine code. It is a journalled vat, one process,
and has no notion of a counted resource.

**The theorem that would make it real.** Effects on the outside world happen exactly once across a crash
(needs a journal record made durable before the effect and a receiver that discards repeats, stated as a
hypothesis); a counted resource is conserved by every step of the specification machine; an update that
spans two vats happens in both or neither.

**Not started.** All three.

**Where the papers are wrong for this project.** The property that makes a contract platform what it is, is
that you need not trust the operator. A trusted cluster gives that up. What can be built here is verified
custodian software: you still trust the cluster's owner, and you know exactly what the software does. The
papers mostly say this ("each requires an additional protocol"). Claiming more would be false.

## 10. Shipminds over branching near-futures

**The capability.** Fork a set of vats many times. Give each fork a different guess at the inputs to come.
Run them ahead of real time with their outputs held back. When the real inputs arrive, keep the fork whose
guesses matched, release its outputs, and discard the rest.

**Exists today.** Nothing. The ingredients are determinism and replay.

**The theorem that would make it real.** If a fork is chosen against the real inputs, its released outputs
are exactly the outputs of one unforked run on those inputs. The hard cases: a fork whose inputs were
partly guessed and partly real, and forks that sent messages to each other.

**Not started.** All of it. It needs snapshots to be cheap: today a fork costs a replay of the whole journal.

**Where the papers are loose.** "Tens of thousands of times faster than real time" is a property of the
models doing the thinking, not of this machine; the machine's part is cheap forks and a correct choice
among them. The material on forecasts that change what they forecast, on forks whose inhabitants acquire
rights, and on charters is political design. There is nothing in it to prove about the machine, and the
papers themselves note that finding a joint strategy for several actors with private views is
NEXP-complete, so it is not a primitive.

---

## In the papers and not in this list

Ideas with definite content that neither the ten above nor the tree address:

- **A pending request after a fork.** One request, one reply slot, one owner. A fork may copy what is
  public about the request but must get its own slot, and the system decides which copies may still receive
  the original answer.
- **Where a choice is still open.** A program that does `a` and then offers `b` or `c` differs from one that
  chose `a;b` or `a;c` at the start, though both leave the same records. A save taken after `a` must keep
  that. Defining "same image" as bisimilar interaction trees already respects it; any coarser comparison
  (records, outputs) does not.
- **"Acted" and "never received" look the same to the sender.** "Unknown" has to be a result a program can
  hold.
- **Strategies must be functions of what the actor can see when it commits.** A plan that picks the right
  action in each of two futures is not usable if the actor cannot tell the futures apart in time.
- **Who may see what is a separate question from who may do what.** The same permissions with different
  disclosure give different interfaces.
- **Sending to something that does not exist yet.** A message addressed to whatever an unanswered request
  will return (promise pipelining, from E).
- **Evidence with a joint distribution.** Four sensors that are each right three times in four support
  opposite conclusions depending on how they are correlated.
- **Sending a sense.** A detector, the procedure to act through it and the law it obeys, as one transferable
  thing; and the test for when a coarse view of a system has dynamics of its own.
- **What a seed must contain.** The capabilities reachable from a starting set by recipes, and the
  certificate that one is unreachable.
- **The machine replaces itself.** The running system checks a proof that a successor refines the same
  specification, compiles it with the compiler it carries, and hands over.

Most of these are small and exact. None should be started before a vat can hold more than one resident.
