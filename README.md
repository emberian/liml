trying to explore the idea of "why did the computer die when you took a screenshot of it and why isn't there a way to not do that"


i still want to explore some of the constructions and techniques more but this is a canonical example repo of gpt-6.2-astra being almost worse than useless when left to its own devices.

agentslop:

# Live Image ML

A resident can ask another world a question, inspect both the answer and the question it answered, and use those grounds to decide what to ask next. It can return an open program that someone else can change and run. Each world owns its journal. The implementation targets a cooperating cluster.

## What comes back to life in a screenshot?

A running interface offers a surface and accepts the events that surface permits. Its wiring has a continuation too. A button can carry a route, a click can install a new subscription, and a later click on the same pixels can reach a different resident. The source calculus lets a resident send a live component together with its current wire. In the runnable graph a capture includes port programs, pending messages, subscription cursors, and the incremental state of the view. [Interaction semantics](METATHEORY.md#live-interaction-and-wiring) · [Runnable ports](REACTIVE-PORTS.md)

Run `python3 examples/reactive_view.py --interactive` and enter `click rail` twice. Both clicks count. Run `python3 examples/membrane_interaction.py` for a three-vat source: the panel keeps one cited reply frozen, follows a changing upstream channel, and clears its displayed answer when its dependent query changes address. Reopening a fork checks new deliveries under that fork’s current grants. [Portable membranes](MEMBRANES.md) · [Certified incremental views](INCREMENTAL-VIEWS.md)

A running component can replace the resident behind an occupied socket. The receiving vat replays its history under local grants and checks a certificate for its future public behavior. A clock change can preserve an observation while changing the proof needed to act on it. [Installing a running resident](RESIDENT-INSTALLATION.md) · [Clock transport and receiving warrants](CIRCLE-TRANSPORT.md)

## The language

A saved continuation may depend on every answer that brought it to its current cut. The resident calculus gives that continuation a source telescope, lets another resident reconstruct it, and describes which evidence a change of fiber requires. The [metatheory](METATHEORY.md) starts with the formation rules and derives composition, suspension and reconstruction. The [ground-language reference](calculus/README.md) explains how to check and execute an authored program with the packaged CakeML worker.

A request key can change while the program is waiting for its reply. The source transports the warrant to the new key and moves the reply back into the saved continuation. The native worker exposes the chosen clock schedule to that continuation. [Equations and execution](EQUATIONS.md) · [Run a converted request](calculus/README.md)

When the reply fiber grows, the saved program can run an archived case immediately or suspend on one newly selected case. A second vat supplies the new callback. The owner checks it against the old callbacks on their shared cases and runs it under the authority at the current cut. The formal account also covers a change in which runs a viewport reveals and a merge between forks with different clock histories. [Growing and merging live requests](GROWTH.md)

A change of instrument may itself be an interactive resident. It can issue several requests for one source question, pause between them, or expose a capability that lets its recipient intervene. A finite strategy solver checks what the recipient can enact using only its observations at each decision. [Transferring an unfinished computation](TRANSFER.md)

A receiving vat can now open a portable instruction table, replay its consumed replies against current evidence, and install a different continuation at the reached cut. A live editing experiment can distinguish two archives that return the same value from their original code. [Opening an unfinished resident](OPEN-IMAGES.md)

A request can also stop inside its key comparison or just after sending its warrant. A receiving vat can grow the reply family and use a callback selected by a previous run. Source conversion scripts can branch on an earlier clock and resume at a saved instruction after evidence changes. [Portable dependent requests](DEPENDENT-FRAMES.md) · [Conversion scripts](CONVERSION-SCRIPTS.md)

A donor can send a proof about the next field of an open screenshot. The receiving vat checks the proof against a particular journal revision and its current warrants. Two archived runs that both show 47 today can verify different predictions for tomorrow's input. [Forecasts for a saved continuation](DEPENDENT-FRAMES.md#what-a-donor-can-predict-about-an-open-revision)

A resident can also declare an operation that did not exist when its caller started. In the survey example, two implementations give the same public clearance `88`. One continuation uses its saved calibration to call an instrument, the other finishes immediately. At a new vat an editor can grow the reply family mid-return. The receiver can reuse an archived proof for inherited cases, ask a donor about just one new case, or supply a checked map from an earlier case to a renamed case. A headless subscriber can select an unpaid case from the offer it actually received. [Resident-declared interfaces](INTERNAL-OPERATIONS.md) · [Warrants at a parked return](SCOPED-REPLY-FAMILIES.md) · [Receiving and editing the live offer](SCOPED-INTERACTIONS.md)

A resident can also change which clock programs count as equivalent. Forked screenshots can pay the remaining predicate cases independently. Merging the branches preserves both contributing proofs when their readings agree, and exposes the two incompatible proofs when they disagree. [Clock equations, forked receipts and protected writes](PRESENTED-CLOCKS.md)

## Try changing the instrument

From the repository root, run these commands with Python 3.10+, a C compiler, and GNU Make. The packaged CakeML kernel links locally on supported arm64 and x86-64 hosts.

```sh
make halfway    # Transfer a partially converted request and receive a run-selected callback
make historical # Resume a conversion script that compares two actual clock histories
make handoff    # Carry and edit an unfinished resident, then resume with its donor offline
make observe    # Receive a reader, change what it observes, run it on two captures
make grow       # Reopen two vats and resume a new reply under two clock schedules
make refoliate  # Run an emitted clock on a suspended builder after a new event arrives
make witness    # Reopen a screenshot waiting for a proof from another vat (requires Candle)
make transport  # Carry a checked proof through a new clock and two platform births
make spatial    # Inspect and extend a live cut in your browser on localhost
make escrow     # Settle a maintenance quote using a transported witness
make resident   # Fork an open program, fill it differently and reopen both journals
make demo       # Original address machine and cross-process handoff
make test
```

In `make observe`, the two original snapshots both report Left. Every program in the original five-instruction language agrees on them. An authored computation now emits the instrument that took its measurement. A recipient replaces one of its reads with a protocol. First a navigator names a cut, then an archive reads the selected recording at that cut. At cut 2 the answers are Left and Right. The recipient's previous write instruction picks up the new measurement and cites the statement that supplied it.

The source programs and changes of instrument are in [the example](examples/revise_instrument.py). The [resident protocol and foundation status](RESIDENTS.md) describes what can cross worlds, what is kernel-checked, and which parts of the research design still need an implementation.

In `make refoliate`, a build has evidence for a platform at one toolchain root. A second platform report becomes visible while the build is waiting. A resident asks another world for a calendar, then computes a new causal grading from its answer. One builder has promised that **every** visible platform is covered. Another needs **some** covered platform. The same edit to their clocks has different consequences for those promises. One builder can commit immediately after its outstanding question returns. The other must obtain the second report and can still lose the right to write. See [resident clocks, evidence and regraft](FOLIATIONS.md).

In `make witness`, the cut contains the same three platforms throughout. Refoliation changes which platforms must share one deployment decision. A resident asks another vat for an image and a Candle proof that every member of the merged class accepts it. Both vats restart while the proof is in flight. The continuation rechecks its hole against the live class and eventually installs a different image. See [the guarded-hole protocol and replay instructions](WITNESSES.md).

In `make transport`, the registry sends the release vat a program. The release vat fills its open parameter, runs it, and disconnects from the registry. The program can still change its own clock and derive a theorem for the new observation. When another platform joins, it sends the registry just that platform’s acceptance table and the image it already carries. The [transport guide](TRANSPORT.md) includes a resumable capture, the composition law, a spatial view of the actual journal, and an escrow whose payment consumes a transported quote.

The earlier vat remains the source of both recordings. Each address image contains code, a captured slot, an ordered history and its settlement state. The vat can move under a stable reference or fork with a fresh one. Run `python3 examples/living_image.py members.json` to place those vats on configured members. See [cluster setup](cluster/README.md).

## What survives a chronoport?

At departure the board has left and right ports. A chronoport adds an arrival that restricts to the left port of the immediately preceding board. A saved left slot can now have two lifts. The growth law permits one such event per history. The receipt records the port at each step. Its receiver checks each edge against the receiver's own history before running the continuation.

Which questions about the grown board can the old board still answer? HOL4 proves that a predicate `Q` on grown addresses descends exactly when `Q(arrival) = Q(old-left)`. The old board then uses the explicit decoder `p ↦ Q(old p)`. “Descends from the left” survives. “Is the new arrival” distinguishes two addresses with the same ancestor. A program running on a carried image can use that distinction.

Both columns below start from the **same saved program and left slot**. Both have the **same entire function restricting final addresses back to departure**.

| | Straight branch | Crossed branch |
|---|---|---|
| Events in time order | idle, idle, grow | swap, swap, grow |
| Candidates before growth | old left | old left |
| Candidates after growth | old left, arrival | old left, arrival |
| Selected destination | arrival | arrival |
| Validated trail in time order | old left, old left, arrival | old right, old left, arrival |
| Program result | **old left** | **old right** |

The program is `["tip", "first", "home", "if-arrival"]`. It tests the destination. For an arrival it returns the first post-departure position in the validated trail. For a retained port it returns home. It never inspects a straight/crossed flag. The HOL theorem `no_composite_only_resume` shows why an endpoint-only serializer loses information. Even an observer that knows the saved image, target, all candidates and the entire composite restriction cannot reproduce every successful result. A forged intermediate port on the correct route is refused.

## Author a continuation

The instruction stream starts with an empty stack and must finish with one address. `home`, `first` and `tip` push the captured, first post-departure and destination addresses respectively. A zero-step run uses home for all three. The theorem `program_observations_exact` characterizes the language. Two carries return identical results for every valid program exactly when these three addresses agree in the address instruction language. If any one differs, its single push instruction distinguishes the carries. `flip` exchanges the two old positions and fixes arrival. Postfix `if-arrival` pops an else value, a then value, and a test, and pushes the chosen value. The runtime also accepts `echo` and `other` for the original continuations. At installation and before evaluation the kernel validates submitted code. Each vat process keeps the image and launches the native CakeML kernel for semantic operations. The image format supports this five-instruction language. Importing an arbitrary Standard ML heap or native closure requires a different representation and a new adequacy proof.

For an interactive session run `python3 cluster/host.py`, send one JSON object per line, and retain the reference returned by `spawn`. The worker's `snapshot` is a JSON string that can be saved and installed in a fresh process. The encoded histories and trails in receipts run newest-first; the user-facing event list and the table above run oldest-first.

## Mechanized layers

| Layer | Checked contract |
|---|---|
| [Carry algebra](hol/carryAlgebraScript.sml) | For partial restrictions, carrying directly and carrying in two stages give a bijection of successful lifts, including under a run index. |
| [Two ports and growth](hol/portViewScript.sml) | Renaming an ordinary board and filling a selected port commute. Once growth marks left, no injective relabeling of the grown board can implement the old swap over that fixed restriction. |
| [Images and paths](hol/liveVatScript.sml) and [composition](hol/vatCompositionScript.sml) | The receiver accepts exactly the valid trails the issuer can construct. Constructing and checking a trail compose at an arbitrary cut in the event list. A pending image has a candidate exactly when its history satisfies the growth rule. |
| [Programs](hol/vatProgramScript.sml) and [turns](hol/vatTurnsScript.sml) | Stack validation checks that the program returns an address. In a serial mailbox, an accepted settlement is absorbing. Every settled result has a matching accepted receipt. |
| [Wire function](cake/vatWireScript.sml) and [CakeML translation](cake/vatTranslationScript.sml) | A translator certificate covers the worker function on every list of naturals. Separate theorems identify its closure in the translated environment and recover the translated declarations from the compiler input. The differential test compares native I/O against HOL evaluation. |
| [Candle](candle/) | An independent HOL Light development restates carry and path laws. Candle has its own theorem-export boundary. |
| [Cluster host](cluster/host.py) | One trusted coordinator serializes requests to each vat. Independent vats can run concurrently. Move installs the image before switching the route. Fork makes a new branch. Process tests exercise these protocol decisions. |

The [cubical source calculus](cubical/ResidentLanguage.agda) gives a proof-relevant interpretation of open programs alongside this HOL4 model. HOL4 represents run paths, intermediate positions and the action of a renaming explicitly as data and functions. The set-level carry theorem here concerns valid lifts of partial functions. General univalence and homotopy fibers of arbitrary types are stronger than that theorem.

## Recheck the proof and compiler boundaries

`make test` exercises the normal executable without a prover installation. For HOL proofs use a built HOL4 checkout. For translation also build the CakeML translator and its `misc/cakeml-heap`, HOL4’s `examples/formal-languages/context-free/simpleSexpParseTheory.uo`, and CakeML’s `compiler/parsing/fromSexpTheory.uo`. If the parser theories were built in a separate directory, set `CAKE_SEXP_LIB` to it. The pins used for this development are HOL4 `a9846ebe221d7c6617188a6bf66f30d5d8136b84` and CakeML `ed31510b3b0d0523283b68ef7066882526d77df9`.

```sh
export HOLDIR=/absolute/path/to/HOL
export CAKEMLDIR=/absolute/path/to/cakeml
make proof
make differential
```

Translation also checks the saved compiler input byte for byte on a warm proof cache. The translator and serializer run serially with a Poly/ML heap cap of 5120 MiB. Override it with `HOL_HEAP_MB` when rebuilding on a different host. To update the generated files after editing the kernel, run `VAT_REGENERATE_KERNEL=1 make translation` and then `python3 cake/replay.py --regenerate` with `CAKE_DIR` set.

The bootstrap compiler used for the native artifacts is CakeML v3400. To obtain it in a fresh directory, run `cake/compile-native.sh --bootstrap /path/to/new-toolchain`. With its release directory in `CAKE_DIR`, `make check-assembly` recompiles the exported declarations and stdin harness for both bundled targets and compares the assembly. Compiler inputs, the small C FFI, assembler/linker, OS, JSON host, and the cluster coordinator each have their own trust boundary. The address-image service trusts the coordinator for ownership and validates structural carries. Its reference directory is volatile. The resident service instead recovers pending questions, statements and local effects from each custodian's store. Both profiles assume cooperating members.

Portable conversion functions use a separate CakeML executable. `make function-worker` links the bundled code for the current machine. `python3 -m calculus.conversion_functions apply FUNCTION.json ARGUMENT.json --backend native` applies two published packages and prints the resulting package. The word interface at `cake/function-worker` accepts a staging depth followed by a counted batch of two length-prefixed package rows. A successful reply starts with `1` and contains the entire result package. An empty line records a rejected input or an exhausted staging budget.

`make function-translation` verifies `cake/function.sexp` against the HOL4 export. To regenerate this executable after editing its semantics, run `FUNCTION_REGENERATE_KERNEL=1 make function-translation` and `cake/function-worker --regenerate` with the same v3400 `CAKE_DIR`. `cake/function-worker --check` compares the two shipped assembly archives with fresh compiler output.

## Continuing the machine

A guarded edit now has a checked correspondence from its selected event fiber and admitted statements to its write decision. Extending this to whole suspended protocols means transporting their remaining choices, reads and effects together. The [research gates](RESIDENTS.md#research-gates) give concrete cases that can refute such a correspondence.
