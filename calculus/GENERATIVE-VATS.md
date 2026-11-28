# Who can resume a generative frame?

A living frame can cross a vat boundary at two different points in its computation. An **unissued key checkpoint** carries the authored frame and the exact intermediate terms of an ordered series of reductions. Each receiving branch can still pick further reductions, a substitution into a different telescope and an extension of the clock. An **issued offer** already has a native plan and clock. It can cross before or after a caller supplies the incoming reply. Both forms are persistent SQLite publications available through `runtime.mesh.Mesh`.

Run the examples from the repository root. The producer needs Agda and `cubical-0.9`. The callback payment example also uses the project's Candle runner. Both examples use the shipped CakeML worker.

```sh
python3 examples/generative_cursor_vats.py
python3 examples/generative_vats.py
python3 examples/generative_trace_choice.py
```

## Fork before the key is known

Call `park-generative-cursor` with `document = {source, occurrence}` or `{source, steps}`. Each step names a child-index path into the current key. The author checks each contraction and saves its resulting term words. The content address covers the ordered steps, source syntax, and checker profile. A checkpoint has neither a native image nor a selected incoming reply.

`mesh.carry_generative_cursor(world, root, target, as_root)` copies this checkpoint to an immutable alias on another vat. Aliases can be forwarded. The original author remains the authority for continuing the source reduction. `mesh.resume_generative_cursor(world, root, branch, owner, extension, regraft=None, further=[])` asks that author to replay the saved steps and check the branch’s specific additional steps, clock suffix and substitution. The recipient verifies the returned publication matches this question and its original root. Native issue runs inside the recipient's registration transaction under its current scoped owner. If the owner changes during the producer round trip, issue refuses and leaves the branch available.

In the three-vat example the original checkpoint crosses A → B → C before either recipient has issued an offer. Both recipients restart without Agda. B retains the original callback. C contracts the remaining projection and closes the callback over an older ticket in a larger telescope. B and C see the same incoming ticket 9 and its transported value 8. B’s callback returns 8 at clock 3. C’s returns 4 at clock 5. The choice between those continuations was still available at the checkpoint. [Three-vat source](../examples/generative_cursor_vats.py)

## Reopen an issued offer

`publish-generative-source` takes `presentation = {source, steps?, extension?, regraft?}`. `issue-generative` takes its returned `root`, an unused `branch`, and `owner`, the full ticket of a current local scoped resident. For `select-generative`, supply the returned branch ticket and an independent natural `reply`. The vat calls the native debt inquiry. A pending response lists the missing `(physical port, key, ticket)` triples in the worker’s order. A completed response contains the native sequence `[3, key, destination, incoming, returned, callback, clock]`.

Each generation interprets the scoped owner’s standing Ground rows at ports 0 and 1. The owner can also mount a direct `proof_rules` entry for a specific port and key, a provider world and inventory root, and a finite list of named alternatives. The candidate ticket must occur in every designated row. `mesh.send_generative(world, branch, ticket, fact)` reserves the actual missing physical fact and asks the addressed donor to supply it from its inventory. The question binds the full native offer, exact selection, owner ticket, receiving process and branch, physical fact and receiving rule. `mesh.receive_generative(question)` recalls the exact donor reply. Candle replays its closed membership proof under the receiving claim. Each successful payment belongs to that selection alone. An absent donor candidate leaves the callback pending. Other Ground namespaces and specialized mapped or strategy rules retain their own interpretation.

`mesh.carry_generative(world, branch, root, target, child, owner)` seals the offer plus its optional selected reply. The child records its immediate parent. It reissues the same plan under its own scoped standing facts and recomputes the outstanding callback obligations. A paid source branch can thus fork into an unpaid destination branch. `reissue-generative` on a live branch takes its previous ticket, a checked publication of the same original source on a chronological clock extension, and the new scoped owner. Its fresh generation starts with an open selection. Old proof questions cannot be reassigned, including when both clocks happen to transport a given numeric ticket identically. [Two-vat source](../examples/generative_vats.py)

## Use a callback in ordinary resident source

Install a `Nat → Nat` leaf in the usual environment query network. Its input is the separately selected incoming reply. The binding below uses the `selection` returned by `select-generative`.

```python
cut = [{"query": "read", "generative": {"world": here, "branch": frame,
        "selection": selected["selection"], "component": "callback"}}]
```

The binding remains usable as new payments arrive for this selection. A resident that performs `read` can suspend, renew the same query after payment, and use its result in a larger computation. A `ticket` in place of `selection` pins the exact paid snapshot as well. Other components are `key`, `destination`, `incoming`, `returned`, and `clock`. Each completed observation has a proof origin committing to the receiving ticket, the entire native result and the particular projection. A fresh observation replays the proof ledger and native judgment. The query's final transaction checks that each reached leaf still has the same pending or paid observation. Protected regrafts also check their captured query at write time.

A resident can also inspect the checked work that produced an offer. `trace-count` takes zero and returns the number of saved contractions. `trace-step(i)` reports whether step `i` exists and the lengths of its occurrence path and encoded intermediate term. `trace-child(i,j)` and `trace-residual(i,j)` return `(true, word)` at an in-bounds position and `(false, 0)` otherwise. The input to each two-index query is a pair of naturals. A zero child index is therefore distinguishable from an absent child. These methods work on an issued branch before a callback has been selected. They expose source evidence under the mounted receiving cut. Paying a callback debt changes the computation’s available facts while preserving this read of the same selection’s source history.

In the trace-choice example two reduction orders, first the function and first the argument, produce the same normalized key, identical 19-word native offers and identical seven-word deliveries. The same resident program reads `trace-child(0,0)` in each world. A zero sends it to `destination(9)` and it returns 10. A one sends it to `callback(9)` and it returns 8. Both interpretations export the same method signatures and supply the same argument. Each proof records exactly the branch the resident actually reached. [Path-sensitive resident source](../examples/generative_trace_choice.py)

`explain-generative` with `branch` and its exact `ticket` returns the source publication, the receiving executable identity, and the premises of the selected continuation. It computes the full required set by asking CakeML about this offer and reply with an empty fact cut, then classifies each required fact as `standing`, `candle`, or `outstanding`. Each Candle entry contains the exact addressed question, witness, proof and kernel-event digest. This lets an auditor inspect the published proof and check which particular fact the current policy financed. Unrelated standing rows do not appear among the listed premises.

## Verification and custody

The source publication records the decoder sources and Agda command identity plus the named Cubical library version. Author-side `runtime.generative_publication.replay(item)` checks the source program again. Receiver-side `validate_publication` checks its content address, source profile and native release. The proof that native inquiry returns precisely the unpaid facts for this program is the HOL4 `AppReturns` theorem `gfa_native_outstanding`; the roster extension preserves the older packet semantics. Each vat records the common program artifacts and the executable actually linked on its own platform. A profile change can require republication. [Source admission](GENERATIVE-FRAMES.md) · [Native execution theorem](../cake/generativeFrameServiceTranslationScript.sml)

The custody refinement identifies exactly what must be paid after a cut or demand changes. A target debt can remain unpaid from the old cut, become relevant for the first time, or reopen after its last admissible source of support disappears. A second live receipt or a standing grant for the same physical fact keeps it funded. Removing every old receipt can therefore preserve delivery; what matters to the worker is whether the target still covers each required fact. The receiver’s interpretation decides which receipts can contribute. `gcu_native_reselection` relates this ordered residual to the receiving worker, and `gcu_native_partial_replacement` proves that a batch of additional grants or admissible proofs removes exactly the debts it covers. [HOL4 custody model](../attic/hol/generativeCustodyScript.sml) · [Native CakeML connection](../attic/cake/generativeCustodyExecutionScript.sml)

The trusted mesh routes source claims to the original producer and proof questions to the owner-selected donor. A content digest identifies bytes. The authority for a claim comes from that addressed service and the current receiving policy. The HOL theorem covers the CakeML closure; the mesh, SQLite transaction boundaries, local linker, and producer custody belong to the operational trust boundary. The source producer must be reachable to elaborate a new branch of a pre-issue checkpoint. An already issued offer runs against the local receiving cut without contacting the source compiler.
