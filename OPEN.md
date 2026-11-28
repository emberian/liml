# Open

The hard items, one per heading. `scripts/doc_checks.py` requires each heading to be `## O<n>. <title>` followed by `Status: open` or `Status: closed by <commit or file>`. An item is closed by a theorem or a measurement that a reader can check, named on the status line. Do not delete a closed item, and do not report a milestone that closes none without saying why.

During the run the same two items, O1 and O2, were reported as "remains open" in six consecutive milestone reports while 1,900 commits landed elsewhere.

## O1. A normalizer and a checker for a dependent language on real syntax
Status: open

The normalizer (`cubical/PureLambda*`) is for simply typed terms. `cubical/GenerativeNormalCheck.agda` decides typing only for terms already in normal form, in a system where a type can mention a term in one constructor. `cubical/ReflectedCalculus.agda` is a dependent syntax with no normalizer. Closing this means: one raw or intrinsic syntax with dependent functions and pairs, a proof that every well-typed term has a normal form, and decidable conversion and type checking for arbitrary terms.

## O2. Compile a typed language with functions to a worker, with a correctness theorem
Status: open

The only languages a worker runs are the first-order ground calculus, the simply typed closures of `function-worker` (interpreted, with fuel), conversion scripts and instruction tables. Every other feature was added as a numbered opcode with its own packet format. Closing this means a compiler from one source language to something a worker executes, and a theorem relating the source semantics to the worker's reply for every program.

## O3. One object language
Status: open

`LANGUAGES` lists 23 term datatypes in the live tree, and Python has two more. The substitution lemma, preservation, progress, termination and normalization are each proved for a different one. Closing this means the count in `scripts/object_languages.py` is 1, or each remaining language has a proved translation into the one that is kept.

## O4. Replace the meaning-indexed syntax
Status: open

`cubical/DependentSyntax.agda` indexes terms by their denotations, and 140 of the 330 live Agda modules depend on it or on `ResidentLanguage.agda`. Statements about it that are named soundness, adequacy or initiality hold by definition. Closing this means those modules are restated over a syntax with decidable equality (O1) or moved to the attic.

## O5. A theorem about a whole worker program
Status: open

The certificates end at a closure in CakeML's source semantics. Closing this for one worker means: the input harness written as a verified program (characteristic formulae or the translator), a `whole_prog_spec` or `semantics_prog` theorem for harness plus kernel over the basis FFI model, and CakeML's `compile_correct` instantiated for the assembly that ships.

## O6. State lives in Python
Status: open

Epochs, grants, revocation, custody, journals and the dataflow graph are Python objects. The HOL functions that model them (`iinstall`, `irewire`, `iupdate`, `ec_step`, `emr_apply`, `run_policy`) are not translated, so the theorems about them are about nothing that runs. Closing this for one state machine means: its step function is in a worker, Python passes the state in and stores the state that comes back, and a theorem says a sequence of worker calls in which each output state is the next input state computes the fold of the step function.

## O7. Agda and HOL say nothing to each other
Status: open

`cubical/GroundEmbedding.agda` and `cubical/ReplyUniverse.agda` contain hand-written copies of `rc_term`. No file states, and nothing checks, that the copies agree with `hol/residentCalculusScript.sml`. Nothing in Agda is compiled or extracted. The one run-time link is Python running the Agda type checker on a generated module and forwarding the numbers it prints to `generativeFrameWorker`; the packet format on the two sides is kept in step by hand. Closing this means a mechanical export with a check, or one definition of each shared format from which both sides are generated.

## O8. Capture a running program
Status: open

What is captured today is a JSON object with a program counter, or a tape of numbers for an instruction table. There are no closures, no heap with sharing and no stack in anything that is saved. This is the question the repository was started for. Closing it means a capture and a restore for a program with first-class functions and mutable references, and a theorem that the restored program's remaining behaviour equals the original's.

## O9. More than one machine
Status: open

`cluster/host.py` is one trusted process that serializes requests. There is no model of a network, of a crash, or of durable storage, and no theorem about more than one process. Closing this starts with a specification machine for a set of vats and a refinement proof for one node with a journal and a crash.

## O10. Candle is beside the system, not in it
Status: open

Candle runs as a separate process on restatements of eleven lemmas. No HOL4 theorem from `hol/` or `cake/` has been checked by Candle, and a theorem is never a value held by a running program. This audit did not run Candle at all. Closing the first part means exporting one theorem of section 1 of `METATHEORY.md` as an OpenTheory article and checking it in Candle.

## O11. Which predicates survive when the fibre grows
Status: open

The founding question. What is proved: a function factors through a map exactly when it is constant on the map's fibres (`observation_factorization`), a function respecting a relation respects its equivalence closure (`rg_zigzag_agreement`), the dependent universal property of a pushout (`cubical/FiberGrowth.agda`), and instances on a board with three addresses. None of these is specific to the question. Closing this needs a statement first: a class of fibrations, a class of predicates, and a claim about transport that is not one of the four facts above.

## O12. Membranes have no definition
Status: open

`runtime/membrane_*.py` is 2,074 lines of feeds, custody and returns. The HOL side is a lemma that filtering a sequence by a range gives a sorted list. Closing this means a definition of a membrane as a boundary with an interposition law, and a proof of the law for every message pattern.

## O13. Examples that do not depend on a proved check
Status: open

`scripts/mutation-known.txt` lists 73 of the 93 examples: 34 in which no worker refuses anything, 1 that calls no worker, and 38 that could not be run on the build box (33 need Candle). For the first 35, a worker that accepted everything would produce the same output. Closing this means the list is empty, by making each example exercise a refusal that matters or by deleting the example.

## O14. The whole tree has never built clean
Status: open

At `1392cbf` five Agda modules and one HOL theory fail and both gates fail (`records/BUILD.md`). With those six in the attic the live tree passes, with two reservations: `framedExperimentChartExecution` needs more Poly/ML heap than the Makefile gives it, and `PurePresentation.agda` needs 52 GB and a heap option `cubical/check.sh` does not pass. Closing this means `make metatheory` and `make attic-proof attic-cubical` pass on one machine from a clean checkout, with the log committed under `records/`.

## O15. The function worker still runs on fuel
Status: open

`fc_fundamental` proves termination, and `function-worker` takes a depth from the host and refuses when it runs out. Closing this means the translated function is the total evaluator, with the termination proof discharging the translator's side condition.

## O16. Unread statements
Status: open

Not read by anyone: the 57 theories in section 4 of `ROOTS`, everything in `attic/`, and `notes/`. A sample of 320 HOL theorems found 4% with independent content. Closing this means each root in section 4 has a ledger line or is moved to the attic.
