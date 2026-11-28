# Returning a reply in a changed coordinate system

An issued request fixes its continuation, its warrant and the clock word along which the warrant travelled. A later instrument can describe the reply in different coordinates. Opcode 34 lets the receiver collect measurements until the recorded instrument programs identify one old reply. It then feeds that reply through the issued request's ordinary return path.

Run `python3 examples/coordinate_return.py` from the repository root. In the example an archived callback expects `200` or `201`. Channel 7 reports band `47` for both. At this cut the old warrant and reply facts would already permit `201` to run. The worker still reports both candidates and asks for channel 9. Using a calibration saved in the archive, channel 9 reports `82`, which identifies `201`. The clock exchanged the two ports, so the continuation receives the pulled-back reply `200`. Revoking the destination warrant prevents this return even when the receiver has both measurements. [Executable example](examples/coordinate_return.py)

## What travels

`seal-coordinate` takes an issued conversion frame, a scope number, a finite domain of old reply numerals, named readout programs, optional rows of history, and the current fact table. The kernel rechecks the six words previously sent with the warrant. The resulting image contains the original frame and the complete coordinate chart. The same issued request can acquire different charts for different instruments. Each such image gets its own observation address.

A readout is a partial program that returns a natural number. It can read a field, compare values, use a lookup table, compose two readings, or recover from an undefined reading. Its first row contains the candidate old reply, the six dispatch words, the branch mode and the selected case ID. The next two rows contain the inspected key-normalization prefix and the saved lexical values. Subsequent rows are the history supplied when the chart was sealed. Old reply candidates vary while the archived context stays fixed. [Readout syntax and semantics](hol/dependentCoordinateProgramScript.sml) · [Source notation](calculus/coordinates.py)

A readout can run on an ordered view of other named readings. This program first asks channel 9 for a value. If that reading is absent, it takes the old reply candidate from channel 7.

```json
{"on-view": {
  "readouts": [{"name": 7, "program": {"field": [0, 0]}}],
  "names": [7, 9],
  "program": {"orElse": [{"field": [1, 1]}, {"field": [0, 1]}]}
}}
```

The undeclared channel gives row `[9]`, so the fallback runs. A defined reading of zero would give `[9, 0]` and return `0` directly. The `names` list controls order and may repeat names. Nested `on-view` programs compose views, and a `then` whose first reading is undefined stays undefined. The source compiler emits ordinary readout instructions that can be sealed and transported with the image. [Reindexing theorem](hol/dependentCoordinatePullbackScript.sml)

`return-coordinate` takes this image, a nonempty collection of named measurements, and the receiver's current facts. For each candidate, the kernel evaluates all the reported channels in that candidate's archived context. A candidate survives exactly when every readout is defined and returns the reported value. Reports from multiple channels intersect their candidate sets. Two measurements can identify a reply even when each alone leaves several possibilities. [Inverse fibers](hol/dependentCoordinateFiberScript.sml)

| Surviving old replies | Worker judgment after the required facts are present |
| --- | --- |
| None | The observations describe no member of the archived domain. |
| At least two | Return the ordered old candidates and all unreported channels whose readouts vary among them. An empty suggestion list means the authored chart cannot distinguish them further. |
| Exactly one | Resume the original selected callback with that old reply, rechecking its dependent result type, live warrant and reply facts at both endpoints. |

How many readings are enough? Fix an old reply and discard every channel undefined there. Each remaining channel rules out precisely the rivals that would give a different answer or no answer. A packet of at most *k* measurements identifies the old reply exactly when at most *k* such channels together rule out every rival, with at least one reading available to send. If another reply agrees everywhere the first can be observed, every truthful report about the first remains consistent with the other. This includes the case where the other reply would answer additional questions. [Joint observability and exact observation budgets](hol/dependentCoordinateObservabilityScript.sml)

An undefined readout can distinguish two candidates from the program's point of view. Only an actual numerical report can be submitted. A suggested channel has at least one possible report that leaves a nonempty, strictly smaller candidate set. Some candidates may have no defined reading on that channel. [Discriminator laws](hol/dependentCoordinateFiberScript.sml)

## What a saved continuation can recover

Consider two histories in which request 7 returned a callback value and request 8 later returned 99. The pushed warrant, current cut and entire latest receipt agree. A continuation can still branch on the earlier callback. In the checked example its value can be any natural number. The authored readout `DCPField 4 10` recovers it from the preceding named receipt. For a continuation that looks up that value in a partial table, the public view suffices exactly when all retained values give the same lookup result, including an absent entry. [Executable two-hop histories and readouts](hol/coordinateHistoryProgramsScript.sml)

For any finite roster, the observer can be compiled into a program over the receiver’s view exactly when histories with equal visible documents agree on its result. When one view combines histories with *m* different results, a sender-side program can supply a local number and a receiver-side program can use it to reconstruct the result. Exactly *m* different numbers are necessary and sufficient in that fiber, provided the sender’s document determines the view and the result. These are guarantees for observing the saved computation. Resuming the full typed request through opcode 34 additionally requires a unique old reply and the current evidence for its return. [Observer compiler](hol/dependentCoordinateDescentScript.sml) · [Minimum authored discriminator](hol/dependentCoordinateRepairScript.sml)

When the reply fiber grows, an archived positive report still certifies a predicate exactly when every new candidate matching its recorded readings satisfies the predicate. A receiver that can ask further questions has more options. It can recover a certificate exactly when every new candidate that agrees with *all available numerical readings* of the actual old reply satisfies the predicate. A new candidate may supply additional readings where the old one is silent. The same criterion applies to a continuation by asking whether each compatible candidate produces its observed result. [Positive certificates and growing fibers](hol/dependentCoordinatePredicatesScript.sml) · [Read-only continuation results](hol/dependentCoordinateReadoutScript.sml)

## Choosing the next measurement

A packet can identify a particular reply using channels defined on that reply. A resident questioning an unknown target has an additional constraint. Every target still possible must be able to answer the next question. The HOL planner `dcs_solve` searches for a decision tree subject to that constraint. Each numeric answer selects a smaller fiber. On an archive of *N* possible replies, searching up to *N* − 1 questions (zero for an empty archive) decides whether any finite tree can identify them all. Opcode 34 exposes the current fiber and its varying channels. The planner runs separately in HOL. [Finite decision theorem](hol/dependentCoordinateStrategyScript.sml#L308)

For example, four archived berths occupy two decks. The deck reader answers for every berth. Each deck has its own berth reader, which returns a number only on that deck. The synthesized tree asks for the deck, then for the berth on the reported deck. Two answers identify all four, and one cannot suffice. Any fixed sequence that every berth can answer can use only the deck reader, so it leaves the two berths on each deck indistinguishable. [Computed interview tree](hol/dependentCoordinateStrategyScript.sml#L258)

## Who vouches for a measurement

For channel `c`, sealed image `I` and observed number `v`, the receiver's fact table must contain `(4 + c, coordinate_key(I), v)`. A trusted custodian decides which instrument statements to admit. The readout program maps possible old replies to instrument values. The live fact supplies evidence of which value the instrument actually reported. Programs and history supplied by the chart's author do not themselves mint that evidence.

`coordinate_key` injectively encodes the complete canonical word list as a natural. Changing the underlying request, chart, lexical history or scope changes the address. Its bit length is one plus the sum of `1 + 2 × bit_length(word)` over the image. This exact name can therefore be large. Roots 0 through 3 retain their existing endpoint authority. In the singleton case the missing-facts response includes the outstanding measurement and old-frame facts together. [Address and namespace proofs](hol/dependentCoordinateAuthorityScript.sml) · [Receiving judgment](hol/dependentCoordinateScript.sml)

The kernel treats an ambiguity as a question about what the observations determine. At that point even revoking every old ticket leaves the candidates and suggested channels unchanged, provided the current measurement evidence stays the same. A successful return preserves the selected old branch, its clock and the reply received by its dependent continuation. [Cut locality](hol/dependentCoordinateDiagnosisScript.sml) · [Receipt admission](hol/dependentCoordinateAdmissionScript.sml)

## A coordinate child in a trusted vat

Run `python3 examples/coordinate_vats.py` to dispatch a converted request, fork a coordinate child, and take readings from two instruments in separate vats. The example closes the router and its member processes with the second answer in transit. Pass `--directory PATH` to retain the three SQLite journals. [Three-vat example](examples/coordinate_vats.py)

At the owner, `start-coordinate` takes a new branch ID, the local issued `conversion` branch ID, the chart's `scope`, `domain`, `readouts`, optional `history`, and a list of `instruments`. Each pin names a `channel`, a vat's `world`, and an immutable `root`. The owner rechecks the parent's issued bytes against its own current cut. A successful fork records the exact dispatch, parent journal position, source archive, and existing flight pin. The parent's pending reply remains addressed to its original provider. The new child has its own branch, questions, and completion. [Resident transitions](runtime/coordinate_store.py)

An instrument publishes a reading with `publish-measurement`, supplying its `root`, the complete sealed `frame`, a `channel`, and a `value`. `Mesh.send_measurement(world, child)` obtains an answer from that pinned vat and returns a ticket. `Mesh.receive_measurement(ticket)` retrieves the journaled answer at its producer, records it at the owner, and submits the observed values to the coordinate judgment. The first question follows instrument registration order. After an ambiguous return the owner asks a routed discriminator proposed by the kernel. An empty inverse image or ambiguity without a routed discriminator remains visible in the returned result. [Instrument publications](runtime/coordinate_instruments.py) · [Trusted-cluster routing](runtime/mesh.py)

An instrument can derive its reading from a completed local query capsule by passing `from_capsule: {"branch": 41, "field": "value"}` to `publish-measurement` in place of the numerical `value`. The immutable root records the capsule program, historical cut, addressed observations, logical and physical prefixes, and terminal receipt. The receiver replays that historical computation before it records the reading, and retains the source run alongside the measurement. A capsule that computes its value from the flight clock can therefore publish the result of that clock calculation. [Historical run replay](runtime/observed_run.py)

A recorded measurement can outlive its authority. Each new attempt checks the receiver's current growth cut, including the modern measurement claims and the original callback's warrant and reply facts. Replaying a delivery ticket returns its original outcome. A new `tick` rechecks the retained observations at the new cut. A successful tick commits one child receipt and one completion event in the same transaction. In the example the two measurements settle the child while the parent's original reply is still in transit. [Fork and restart regression](tests/test_coordinate_journal.py)
