# A hole that two cases must fill together

A release screenshot contains a staged write and a continuation waiting for a deployable image. All three platforms are visible at cutoff 3, and the builder already holds its ordinary ABI receipt. Platform 11 can use images 11, 17 or 23. Platform 12 can use 13, 17 or 23. Platform 13 can use 19 or 23. Within a release group the observer distinguishes events by clock rank. Two platforms at the same rank must share an image.

| Anchor 11's current class | What the release builder can do |
|---|---|
| 11 and 12 | Ask Registry for one image acceptable to both. Registry offers 17, with one membership proof step for each platform. |
| 11, 12 and 13 by the time that reply arrives | Record the old reply at its historical scope. Leave the hole open. Platform 13 excludes 17. |
| 11, 12 and 13 on the next attempt | Registry offers 23. Release replays the proof, binds 23, and uses the binding in its own guarded write. |

The clock resident performs both changes on the same history and at the same cutoff. This tests a change in **which cases the observer can distinguish** even when it retains every event. [Three-platform example](../examples/witness_hole.py)

## Writing the continuation

After `stage`, the relevant fragment of the resident source is

```json
[
  {"await-common": {"world": 20, "root": 81, "anchor": 11, "cite": []}},
  {"regraft": {"value": {"witness": 0}}}
]
```

The anchor names an event. The owner first selects the group at the proposal's current cut or leaf, then selects its members with the anchor's rank. Each member's sealed `accepts` list names the outputs it permits. A member with no alternatives prevents filling. An invisible anchor keeps the hole blocked until a view exposes it again.

The binder `{"witness": 0}` reads a checked filling. Ordinary `field` expressions still index the rows received through ordinary `ask` instructions. An effect can depend on both. A later `await-common` can even use an earlier witness to name its provider, inventory or anchor. When it needs to issue a new ticket, the owner re-evaluates those operands at the declaration's original lexical scope with the renewed witness. A previously issued ordinary question retains its address. The journal keeps the citations for effects that have already happened.

The provider pins its search order by publishing a `publish-witnesses` inventory. Its reply contains the candidate and an index into each member's alternatives. A receiving vat regenerates the precise HOL statement using the claim on its outstanding ticket, supplies the indices to Candle as proof steps, and compares the exported theorem digest. The steps must establish membership of the *same* candidate in every list. A receipt for a different successful candidate gives a different theorem. A provider with an incomplete inventory can truthfully have no offer even when a third party knows a solution. The waiting branch stays open. [Proof profile](../candle/common.py) · [Inventory search law](../attic/hol/witnessInventoryScript.sml)

For a case with a historical commitment, a singleton acceptance list pins that output. Two merged cases pinned to different outputs cannot share a filling. Even pairwise compatibility is insufficient. The sets `{7,11}`, `{11,13}` and `{7,13}` overlap in pairs and have empty total intersection. A process test keeps the hole open across restart with all ordinary receipts present. [Guarded-hole law](../hol/witnessHoleScript.sml) · [Three-case obstruction](../tests/test_hole_impossible.py)

## When a proof arrives late

The request, the provider's reply and the received result live in the custodians' journals. A ticket identifies the caller, branch, delivery slot and provider. `Mesh.advance` normally sends and delivers it. `Mesh.send_witness` and `Mesh.receive_witness` expose the same exchange in two steps, so the image can suspend and both custodians can restart with a proof in transit.

If a later tick discovers that a pending request belongs to a displaced view or provider, it retires the old ticket and can issue a fresh one. The new question can proceed even when the old provider is unavailable. An eventual reply on the retired ticket belongs to its own historical exchange.

The receiver runs Candle outside its database write transaction. Immediately before binding the candidate it reads the current proposal again under the writer lock, checks the ticket, and compares the certified judgment with the current one. The native checker validates membership for every case. At a later use, the owner checks that the stored proof still names the active judgment. A new clock can reopen a filled binding before the next instruction consumes it. Regrafting also checks the write grant and target version. A valid proof can supply an operand even after a grant rotates, while the old proposal has lost its authority to write.

Every use checks a claim naming the owner, branch, immutable history, anchor, level, group, cut or leaf, quantifier, complete grading and membership, and each class member's alternatives. The original `await-common` form asks for a fresh proof on a change of scope. A resident can also supply a transport expression to reuse evidence in the proof of the new claim. [HOL4 class projection](../hol/clockClassScript.sml) · [Current-cut decision](../hol/commonWitnessScript.sml)

## Authoring the transport

This resident offers archived proofs for platforms that were visible in the immediately preceding fiber and still accept the candidate. A returning platform goes back to the provider under this particular policy.

```json
{"await-common": {
  "world": 20, "root": 81, "anchor": 11, "cite": [],
  "transport": {"if": [{"case": "existed"},
                       {"if": [{"case": "accepts"}, {"add": [1, {"case": "id"}]}, 0]},
                       0]}
}}
```

The machine evaluates the expression on each target premise. Returning zero leaves an obligation. Returning `k + 1` offers the archived proof from event `k`. A target can use that donor only under the same event ID and matching contract, once the receiver has checked the evidence. This preserves identity when two platforms happen to list the same alternatives. The simpler expression `{"add": [1, {"case": "id"}]}` also offers a previously culled event's proof when its platform returns.

The case binder supplies `id`, `existed`, `candidate`, `old_history`, `new_history`, `old_level`, `new_level`, and `accepts`. The two boolean fields use 0 and 1. A policy can also read a cited receipt, use a previously checked `witness`, or await a `param`. A maker can `emit` a form with some parameters specialized. Its recipient can `plant` the form and `fill` an open parameter with an expression such as the donor selection above. At execution, the case belongs to the recipient's current target. A literal statement index cannot reach the synthetic case row. [Compiled policy and composition theorems](../attic/hol/transportSourceScript.sml) · [Source and execution examples](../tests/test_transport_language.py)

### What travels on a ticket

The original fill fixes the witness for a transport. Its receipt can move between observations of the same anchor in the same branch, under the same provider and sealed inventory, along a conservative history extension. A fork or a different inventory starts a fresh family. If all selected rows have evidence, the owner checks the new Candle theorem locally, including while the provider is offline. Otherwise the provider receives the target scope, the fixed candidate, and the outstanding case contracts. The scope still identifies the whole cut. If the inventory or a new case rejects that candidate, the hole records a refusal. The original proof and candidate remain inspectable.

In the owner journal, `fill.question.claim` describes the actual ticket. On a transported fill, `fill.claim` describes the complete theorem for the target. `fill.transport.sources` identifies each carried case and the digest of the receipt used for it. The immediate predecessor can differ from that receipt when an older case returns. `residual` names every contract sent for attestation, `unseen` names contracts absent from the family's archive, and `delta_event_sha256` identifies a successful remote attestation. Local and remote jobs survive restart. Admission rechecks the selected route and current cut after Candle returns. [Journal implementation](../runtime/witness_transport.py) · [Offline return and birth](../tests/test_transport_archive.py) · [Restart during local replay](../tests/test_local_transport_race.py)

## Running with Candle

Run `make witness` in a checkout with an installed Candle runner. The trusted operator can configure `CANDLE_ROOT` for the pinned upstream source and x86-64 Linux binary, or `CANDLE_DOCKER_TREE` for a locally built x86-64 Candle tree used with offline Docker. A checkout can point `build/candle-docker` at that tree. See [Candle setup and proof boundaries](../../candle/README.md).

To keep a screenshot at the point where the provider has answered and the resident still owes a fill, use `python3 examples/witness_hole.py --capture parked` with a fresh directory. Use `python3 examples/witness_hole.py --resume parked` to reopen both journals, refoliate, deliver the first reply and resume the protected write. With a saved owner claim and addressed reply, `python3 -m candle.common owner-claim.json provider-reply.json --save-event witness.event` replays the actual derivation independently and saves its sequent and definition context.

The HOL4 development covers the finite judgment and its worker decision. Candle independently checks the supplied finite membership proof. The owner vouches for the published history and its event contracts, and the Python adapter supplies their HOL encoding. SQLite and the cluster transport provide persistence and custody. This implementation uses those assumptions directly.
