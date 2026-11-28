# Checking resident claims with Candle

Run `python3 candle/check.py` from the repository root on x86-64 Linux with an installed Candle checkout at `~/dev/candle`. Set `CANDLE_ROOT` or pass `--candle-root PATH` for another checkout. To retain the kernel output, add `--save-event carry.event`. The checker starts a fresh process, loads the HOL Light prelude through `theorems.ml`, and submits `Carry.ml` on stdin. It reads the list of prelude files from the pinned commit. The executable and loaded files come from the chosen runner's trusted installation. An optional command after `--` can start the same process on a remote Linux host.

```sh
python3 candle/check.py -- ssh proof-host 'cd ~/dev/candle/candle/build && exec stdbuf -oL ./cake --candle'
```

## What the six claims establish

A restriction takes a newer address to the older one from which it descends. `VAT_CARRY_COMPOSE` identifies the fiber of a composite with the existence of a compatible intermediate address. `VAT_PARTIAL_CARRY_FACTOR` proves that intermediate unique for a successful two-edge carry when the newer edge relation is single-valued. The relations may be undefined on some inputs. The HOL4 theory `carryAlgebra` expresses partial maps with options and supplies the forward and inverse maps of a bijection with staged witnesses.

The remaining four claims concern the two routes `Idle, Idle, Grow` and `Swap, Swap, Grow` in chronological order. Three Boolean projections encode the HOL4 addresses `Old Lhs`, `Old Rhs` and `Arrival`. The address-table theorem checks closure and the restriction table on these three projections. The ambient function type contains other functions. Both composite restrictions agree on every terminal selector. Starting from the same saved left port and ending at Arrival, the first post-departure address is left on the idle route and right on the swap route. An explicit negated equality proves the distinction. The checker also submits the contrary equality to `REFL_TAC` and requires its actual failure.

The Candle script is an independent HOL Light formulation. It transfers no HOL4 proof objects. HOL4 separately covers arbitrary histories, receipt validation, restore and the executable CakeML program. The Candle claims cover the carry law and the three-step counterexample.

## Replay record

The 2026-11-27 run used [Candle source at bc9fdcf897ff93d921d095f10f11048be35ef493](https://github.com/CakeML/candle/tree/bc9fdcf897ff93d921d095f10f11048be35ef493) with its prescribed [CakeML x64 release 3286](https://cakeml.org/regression/artefacts/3286/cake-x64-64.tar.gz). The archive SHA-256 was `4e074090eb04d8fdfb62536457adb31c98e1b17f6cd66c9483806601251053b7`. Both builds used the existing Candle REPL protocol. The local Docker run linked the release assembly and basis FFI using the repository's two patches and the release Makefile's Linux flags. Its binary SHA-256 was `d361be3839f31811328d5a0da1ecea15a8a73f369c77e34a288355f16bb930d3`. A second run used the existing persvati binary, SHA-256 `252490b6064b9a2eaf51ec4f96dabea93aeeb4ea7d0b3d367b7086bd18958d1f`.

Both produced identical bytes from `Kernel.print_thm` for the conjunction of all six theorems. The sequent has empty hypotheses. Its context contains twenty constant specifications, equality, and the primitive types `bool` and `fun`, with zero `NewAxiom` updates. The checker compares the exact event text from its header through the final context entry against SHA-256 `223ae0fe272c721654a33fd13a7e5952a2e8686991aeb0e0b19c657d6ca5431f`. The optional `--log FILE` captures the complete REPL transcript.

## Universal laws for a changed view

`python3 candle/check.py --profile foliation` replays [five HOL Light theorems](Foliation.ml). The old and new fibers are arbitrary predicates over a type. If the old fiber was covered under an unchanged evidence test and old membership is decidable, completion of the new fiber is equivalent to completion of just its members outside the old fiber. This covers removal, insertion and combinations of both. A retained member whose witness is still accepted supplies that very witness to an existential claim. Two observation images give equal answers to every universal predicate exactly when they have the same members. The epoch-aware grant transition and concrete receipt match live in the HOL4 model. Candle separately establishes that revoking present authority excludes every regraft step under the grant relation.

The last theorem exhibits an actual unmet obligation. The old fiber contains only True and the new fiber contains both truth values. The predicate “is True” covered the old fiber. False witnesses failure on the new one. The local replay emitted a closed sequent and definition context of 52,381 bytes with zero axiom updates. The checked digest is `f28b43c58d6df4a706697eab6a0a2b6a454439394d144a2dba2c51d04e6ee3c7`.

## Proving the residual for a new request

```sh
python3 candle/repair.py candle/repair-example.json --save-event repair.event
```

Supply [a JSON request](repair-example.json) containing `targets`, `statements` and a proposed `missing` set. Each target names a custodian world, immutable root, method, argument and expected answer. Each statement prefixes those five fields with the caller, branch and delivery slot. The [fixed proof recipe](repair.py) takes the five semantic fields from each statement to obtain `known`. Different deliveries can therefore support the same demand. The caller supplies the admitted rows and the targets of interest.

For each new input, the kernel checks both that `missing` is exactly `targets` minus `known` and that, for every predicate on a semantic key, knowing it holds on `known` makes coverage of `targets` equivalent to coverage of `missing`. A failing certificate cannot produce that theorem. The worked request asks about arguments 11 and 12 at root 4. Its evidence for argument 12 comes from root 3. Even with the same answer, argument 12 at root 4 remains due.

The optional event file retains the exact bit-encoded sequent and the pinned prelude's definition context. Keep the input with the event so another resident can replay the calculation. The Python adapter defines the interpretation of JSON as HOL terms. A proof connecting that interpretation to the native wire format remains open. Establishing that a target came from a particular cut, or that a statement was admitted by a particular custodian, remains the responsibility of the vat.

The profile accepts up to 64 rows in each list, unsigned 64-bit fields and at most 16,384 compared bits. Each of the five fields gets a distinct argument in the HOL term. That retains field boundaries even when two different keys consist of the same bits concatenated. The worked request produced a 200,962-byte event with SHA-256 `01a468f7584020db18a6df005758865b21f1cdc8ecc60240c61ae05186c93f48`.

To use a request captured by the resident release example, run the following from the repository root with the example's vat worker configured. The first command exports the checkpoint immediately after the fiber grows. The second replays it on the Candle installation chosen above.

```sh
python3 -B examples/refoliate.py --repair-request release-repair.json
python3 candle/repair.py release-repair.json --save-event release-repair.event
```

In the native run, the waiting builder had a statement from world 20 for method 6, argument 41 and answer 37 at root 81. The new target asked the same question at root 82. Candle proved that precisely the root-82 demand remained. Changing only `missing` to `[]` made Candle report an unsolved goal and the checker exit with status 1. The kernel event from the successful checkpoint is 300,733 bytes with SHA-256 `cd34a711de639130455d0228c587dd66d0c547d88732041b31f9a4379415a02b`.

## Which part belongs in the prover?

HOL4's CakeML translator supplies an executable closure with a theorem relating it to the source function. That fits the resident deciding a cut, calculating missing obligations, and checking the current grant at the owner. Candle fits a resident receiving a mathematical claim after deployment. It can replay a proof for a statement a different resident chose. Candle itself was constructed in HOL4 using CakeML. The roles can be combined in one application, as in the published OpenTheory article checker built on the Candle kernel. [Candle's end-to-end theorem](https://doi.org/10.1007/s10817-025-09743-8) · [Verified OpenTheory proof checker](https://cakeml.org/jlamp20.pdf)

A theorem export identifies a sequent and its logical context. A peer can reproduce it from an approved proof recipe or replayable article. A recipient must still connect the theorem's hypotheses to observations at its chosen cut, permitted definitions and trusted evidence. A write additionally checks its present authority at the journal transition.

The upstream soundness theorem concerns the dedicated `kernel_ffi` event. The locally linked release FFI writes that channel to stdout alongside ordinary REPL text. These replays control the ML source supplied to the REPL. Accepting arbitrary resident-authored ML would require preserving the dedicated channel at the embedding boundary, or using a proof-data checker with a fixed input language. A pasted line of theorem-shaped text has no authority in either design.

## A common-witness proof that can travel between vats

A refoliation can give several cases one observable name. For the resulting guarded hole, a provider chooses one candidate and sends the recipient a finite proof. The proof supplies an index into each case’s acceptable alternatives. For example, a hole with cases `[[4,[8,9]],[6,[10,8]]]` accepts candidate `8` with proof steps `[0,1]`.

The provider runs `candle.common.prove(scope, cases, witness)`. The recipient calls `verify(scope, cases, witness, certificate)` with the case table and scope reconstructed by its own vat. In a fresh Candle kernel each supplied step constructs the equality disjunct and projects the corresponding premise for its case. The resulting closed theorem establishes literal membership in every case. It also says that for any predicate of scope, case and value, evidence for that case’s acceptable alternatives entails evidence for the chosen value there. The theorem spells out the exact ordered scope, event IDs, alternatives and witness. A nonempty case with no suitable alternative has no such proof, and a vanished case class leaves the hole unfilled.

The proof object carries its profile, the membership steps and the digest of the provider’s Candle export. Replaying those steps under a different current scope can still produce a theorem if the witness happens to work there. Its sequent has a different digest, so the old certificate fails and the provider can issue a fresh one. A changed proof step that selects a different value fails inside Candle itself. The owner checks whether this cut is still current when it installs a checked result. The JSON-to-HOL term construction, the origin of the owner’s finite acceptance tables and its journal transaction are part of the host boundary. [Common witness profile](common.py)

To inspect a portable proof, save the owner’s `{"scope":[...],"cases":[...]}` claim and the provider’s addressed reply. From the repository root run `python3 -m candle.common claim.json reply.json --save-event witness.event`. The event contains the independently checked kernel sequent and its logical context. The custodian additionally checks the ticket, live class, and witness before making it available to the continuation.

An installed x86-64 Linux Candle can run directly with `CANDLE_ROOT` set to its checkout. The default is `~/dev/candle`. For a local Linux/amd64 binary under Docker, set `CANDLE_DOCKER_TREE` to the built Candle source tree containing `candle/build/cake`. With default configuration the repo also recognizes an installed tree at `build/candle-docker`. The runner mounts the tree read-only, uses the existing `debian:bookworm-slim` image and disables networking. Sites with their own runner can set `CANDLE_RUNNER` to a JSON argument vector. These settings belong to the local custodian.

## Transporting a checked witness through a clock change

Suppose the old observation had platform 11 with offers `[7,9]` and witness 7. The new clock groups platform 12 with it. Platform 12 offers `[9,7]`. The owner can ask for one proof step for platform 12 and keep the proof already held for platform 11. The residual receipt uses the new scope and contains just platform 12. The following constructs the complete target receipt from those two inputs.

```python
from candle.transport import compose

target = {"scope": new_scope, "cases": [[12, [9, 7]], [11, [7, 9]]]}
proof = compose(target, 7, [
    {"claim": old_claim, "proof": old_proof},
    {"claim": delta_claim, "proof": delta_proof},
], source_for_case=[1, 0])
```

A source can itself be a transported receipt. For each selected row the owner replays its source theorem in Candle, specializes the universally quantified acceptance predicate to use the destination context, and projects the row’s membership proof and conditional acceptance statement. The conclusion still requires evidence for the destination’s admissible alternatives. For a pure clock change, this gives the same row proofs specialized at the new scope. The ordered row, complete offer and candidate remain in the kernel-checked proposition. The owner supplies the eligibility of an archived receipt, the authenticity of a new delta and the authority to act at this cut. Those facts concern the vat’s journal.

The receipt records a derivation graph. Its leaves contain the original witness steps and anchored scopes. Each internal row names its supplying theorem and row index. The standalone replay command above rechecks every archived event and reconstructs the target sequent. The order of rows in the target determines the order of conjuncts in the exported sequent. Composing two routes with the same target, candidate and verified rows produces the same exported sequent even when their derivation graphs differ.

For long runs the producer composes chains of row projections back to their original leaves after twelve graph nodes or 192 row appearances. It checks the theorem event for each intermediate receipt before shortening its route. The compact result can be replayed from its selected original leaf derivations. Previous checkpoints still carry their intermediate receipts. The finite profile admits up to 64 target rows and one original leaf per row. [Proof transport](transport.py)

### Transport through an authored map of cases

A receiver may project an archived case into a renamed case with a different menu of alternatives. Supply `row_maps` to `candle.transport.compose`. Each entry contains a source receipt index, a row index in that receipt, and the destination position for every occurrence in the old row. Source and destination values must agree at those positions. One old row can supply two new sites with different names and menus.

For example, suppose an archived case offers `[1, 88, 1]`. It supplies the new row `[88, 9, 1, 1]` via positions `[3, 0, 2]`. A subsequent map to `[9, 1, 88, 1]` with positions `[2, 0, 3, 1]` composes to `[1, 2, 3]`. This retains which occurrence of the repeated alternative each step selected. A single common witness in the two menus is insufficient for this operation. Each possible old selection must have an image.

Candle specializes the old universally quantified acceptance predicate to the receiving clock and case. It transports the old membership disjunction forward along the position map and pulls the receiving assumptions back to the old alternatives. The exported closed theorem mentions the complete destination table. Its event digest can agree for staged and direct transport. The nodes of a `common-row-map-v1` certificate additionally record the position maps. Compacting a long chain verifies the removed intermediates and stores the composed positions. A receiver that observes the intervening cuts needs their original journal. Choosing which maps may pay a live obligation belongs to the receiver. [Certificate elaboration](rowmap.py) · [Graph composition and replay](transport.py)
