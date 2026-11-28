# Portable live bindings

A resident can emit the program that reads a screen and a policy for opening each of its inputs. In the three-vat example, one input keeps its original cited reading of 17. A second follows a channel that selects a lens. The third opens as a named hole. A recipient binds the hole to a lens provider. When the selector changes from 40 to 41, the next question changes from `lens(40)` to `lens(41)`. Its old answer disappears from the panel while the reading of 17 stays visible. [Run the distributed example](../examples/membrane_vats.py) · [Run the reactive panel](../examples/membrane_interaction.py)

## Emit, capture and open

The optional `membrane` member of a resident's final `emit` instruction supplies one binding for each `ask` in the emitted program. Its final `put` describes the proposed value, target version and citations. Evaluating the proposal at the recipient has no effect on the origin's target. This example fragment uses a calibration statement at outer index 0 to select the live channel's vat.

```python
{
    "emit": {
        "program": instrument,
        "bind": {}, "cite": [0],
        "membrane": [
            {"freeze": 0},
            {"live": {"world": {"field": [0, "world"]}, "channel": 51}},
            {"hole": "lens"},
        ],
    },
}
```

After the emitter runs, publish its actual output with `publish-membrane` and open it with `mesh.open_membrane(world, emitter, root, target, child)`. An outer freeze must name a row cited by that emission. The resulting binding retains all eight words, including its original caller, branch, ticket, provider, root, method, argument and value. The receiving program can inspect any of those fields. The custodian evaluates its newly authored downstream questions using the rows admitted at this opening. [Resident capture](../runtime/membrane_program.py) · [Surface syntax](../runtime/language.py)

A binding edit names the receiving branch, its current revision and the binder's index. Here the viewer binds the third read to a lens provider.

```python
view = mesh.invoke(2, {"op": "membrane-view", "branch": 81})
mesh.invoke(2, {
    "op": "edit-membrane", "branch": 81, "revision": view["revision"], "index": 2,
    "binding": {"live": {"world": 3, "channel": 52}},
})
view = mesh.poll_membrane(2, 81, 2)
```

The recipient may also freeze a currently present channel observation with `{"freeze": true}`, leave an input as `{"hole":"lens"}`, or restore its published binding with `{"original":true}`. A frozen channel reading remembers the logical subject at which the recipient obtained it. Recomputing a different subject exposes a frozen mismatch and withdraws its row. Opening a different channel for the same logical question records the new provider in the actual cited row. [Branch edits and custody](../runtime/membrane_store.py)

## Channels, generations and holes

A channel handle consists of a vat and a channel number. Each `publish-channel` turn advances its current generation by one and attaches a previously published immutable method table. An empty table is a meaningful update. It can remove a result that a later publication restores. The producer records an answered method call as a full statement, and a missing method or argument as an explicit absence at that particular root. A poll at the latest generation returns `caught_up` on the view and leaves the revision in place. [Channel journal](../runtime/membrane_channels.py)

A subscriber selects its world and channel with the binding. The resident program computes method and argument. Each changed selector gets a fresh subscription. `mesh.send_membrane` leaves an issued generation on the producer for a subsequent `mesh.receive_membrane`, which can run after either vat restarts. A delayed generation from a replaced binding cannot supply the new read. When a branch moves, the new subscriber may continue immediately after an authentic recorded generation. Its first new result carries its own caller and ticket. The copied predecessor retains the original issuance. [Router operations](../runtime/membrane_router.py)

On an edit or delivery, the vat scans the slots in lexical order. It recomputes an address when an earlier row the expression reads has changed. A previous evaluation of the same immutable program can reuse an unchanged binding's evidence and obstruction. A missing earlier row blocks addresses that depend on it. Independent later rows can still drive their own views. An imported or returned image undergoes a fresh reconstruction. In the UI example the projection sends changed readings and withdrawals to typed interaction-net inputs. A restored FIFO with a queued withdrawal is reconciled with a newly arrived reading. [Incremental readout](../runtime/membrane_readout.py) · [Interaction-net projection](../runtime/membrane_interaction.py)

## Replay every occurrence into a receiving cut

An event subscriber can observe two separate publications of 90 even if the screen would show 90 throughout. A changed upstream selector can then invalidate the lens row. The lens provider can subsequently report an explicit absence for the new address. Both three-vat panels use the packaged CakeML admission worker to decide which deliveries reach the open screen. The occurrence example counts all four events in order. The payload distinguishes the dependent invalidation from the provider's own withdrawal. [Run the occurrence example](../examples/membrane_occurrences.py)

Use `membrane-events` with a branch, an exclusive `after` revision and a positive `limit` to read a contiguous page. Each local revision records its direct binder, any indirect changes in visible rows, and the resulting status and proposed value. A new branch starts at revision zero with its captured signal values. Edits and actual deliveries produce subsequent events. Repeating an already accepted delivery or polling a caught-up channel leaves the log unchanged. Earlier journals can reconstruct these pages by replaying their stored publication, edits and channel receipts. [Revision feed](../runtime/membrane_feed.py)

`MembraneOccurrences` offers one matching revision at a time to a dedicated interaction-net event route. The receiver's accepted cursor advances only when that route admits the occurrence. Restoring a graph snapshot restores its pending occurrence and cursor. A denied turn can retry the same revision, and later matching occurrences wait. A new route can start from a requested historical revision. Its distinct epoch prevents a delayed packet for an old binding from acknowledging it. A subscriber can catch up while the source vat retains and serves the journal, delivery proceeds in order, and the receiver eventually admits each requested event. A disconnected receiver can retain its cut and resume when the source returns. [Event subscription and receiver cursor](../runtime/membrane_occurrences.py) · [Filtered history](../hol/membraneEventHistoryScript.sml) · [Admitted event prefix](../hol/membraneEventConsumerScript.sml)

## Return a proposed edit

An origin can designate a single remote branch as writer and transfer that right while several copies retain the full historical proposal. The cargo example crosses three vats, survives a restart and rejects a delayed generation after the right returns to its original holder. [Exclusive endpoints and fork joins](ENDPOINTS.md)

The origin stages the source root and protected target with `open-membrane-return`. A receiving vat may fork, change which sensors it follows, and return a sealed proposal. In one origin transaction, the vat replays the candidate's addresses, receipts and proposed value against the original source. It checks the current grant, its generation, the shared target version and any prior settlement. In the example the old epoch stays revoked after regrant. A fresh staging under epoch 3 accepts 110 with its three cited rows. A competing fork at the old version loses. [Origin settlement](../runtime/membrane_return.py)

Receipt provenance uses the addressed stores of a cooperating cluster. A remote reading states what its provider published at a particular generation. Further publications are learned by advancing the subscription. Port admission and the origin's current write authority are separate decisions. The numerical address evaluation and ticket checks use the existing CakeML worker. The HOL4 results establish their connection to resident expressions, composition of admitted prefixes, and locality of the subsequent computation. Journal custody, cursor transport, asynchronous routing and transactional settlement run in Python and SQLite. The current surface handles finite ask telescopes with a numeric terminal proposal and exposes their citations and withdrawals to the interaction graph. [Addressed admission](../cake/residentSubscriptionScript.sml) · [Routed subjects and carried generations](../cake/residentChannelObservationScript.sml) · [Continuation locality](../cake/residentSubscriptionLocalityScript.sml)
