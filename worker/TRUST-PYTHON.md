# What the Python is trusted for

This lists what `examples/reactive_view.py` and `examples/membrane_interaction.py` still depend on in Python after the worker took over slot state. Both demos pass `permit = lambda route: True`, so every refusal in their output is the worker's. Line numbers refer to `runtime/interaction_net.py` unless another file is named.

## On the path of every request

1. **Names are numbered injectively.** `Names` (179) gives each port, slot and origin string the next unused number and never reuses one. `"local"` is 0, the birth of a slot that was never bound. Two strings that shared a number would share a slot, a route field or a grant. The table lives in the Python process and is rebuilt in a different order after `resume`, which is sound because images store strings.
2. **Payload encoding is injective and deterministic.** `payload_words` (167) sends a payload as the UTF-8 bytes of its compact JSON (`runtime/json_words.py`), one word per byte. The worker's "changed payload" answer is equality of these word lists. The encoding is injective only within one payload kind, and the kind of a slot is a Python fact (`Slot.kind`). `payload()` (50) type-checks every value before it is queued.
3. **Python sends the envelope it means and acts on the reply.** `advance` (593) builds the request from the queued `Delivery`, and does what the reply says: nothing on 0, no reaction on 1, the node function on 2. It no longer writes a cursor or a value. A Python that ignored a 0 could still run a node function on a refused payload.
4. **The event bit is Python's.** The `ev` word of request 2 comes from `Slot.mode`. It changes only whether an accepted, unchanged payload reacts. It cannot make the worker accept an envelope.
5. **Plan, then the same envelope.** Before a viewport, a resident machine or a demand gate reacts, Python sends request 12, reacts, then sends request 2 with the same words and raises if the two answers differ (620 to 633). Neither demo has such a node.
6. **The transport.** `cake/word_worker.py` writes one line and reads one line under a lock. `cake/replay.py` chooses the executable: the `LIVE_STATE_WORKER` variable if set, otherwise the archive in `cake/generated/` linked by the system C compiler with `basis_ffi.c` and cached under `build/native/` by a hash of its inputs. Nothing authenticates the process at the other end of the pipe.
7. **The worker's state is the process.** It is lost when the process exits. Python then raises on the next request. Nothing is written to disk by the worker.

## Scheduling and dataflow, not moved

8. **Fan-out order and the queue.** `_subscribers` and `_queue` choose which envelopes are attempted and in what order. `_rebind` (503) queues a signal source's current value for a new subscriber. A dropped or reordered envelope is not detected by the worker.
9. **Output ports.** Each port's output value and revision are Python state (`Port.value`, `Port.revision`). `_emit` (490) suppresses an unchanged signal and increments the revision, and that revision is the cursor of every envelope the graph generates. The worker checks that cursors on a route increase. It does not check that Python numbered them honestly.
10. **Node functions.** `_compute` (545): `switch` (which also decides to rebind its own data slot from the selected port name), `match`, `render`, `count`, `hold`, `react`, `word`, `view`, plus `lookup`, `fold` and `not`, which the demos do not use. Their inputs are read from the worker with request 3. Their results, the count and fold states and the view patch list are Python's.
11. **The `permit` callback.** Its answer is the host bit of request 2. It is now asked for every queued envelope, including ones on replaced routes, which the old code skipped.
12. **Type and shape checks.** `signature` (65), `connect` and `reply` refuse a route whose endpoints have different payload kinds or modes.

## Images

13. **Snapshots are returned unmodified.** `snapshot` stores the worker's answer to request 13 (every cell, law, guarded target and custody head) beside the name table and the graph's own dataflow (port programs, output values, queue, subscribers, patches), as image version 6. `resume` gives the name table back to `Names` before any name is numbered, sends the saved words as request 14 to a fresh worker and raises unless it answers that no item was refused. Python no longer reads or installs a slot. `wire_resume_replies` covers the worker's side for an image that comes back as it was written; an edited image installs whatever it says.
14. **The grant law is in the image.** A revocation made before `snapshot` holds in the resumed graph and in every fork without being repeated (`wire_revocation_survives_resume`, `wire_revoked_token_dead_after_resume`; `reactive_view.py` prints `inherited_revocation`, which the lax build changes). The host's `permit` callback is still the destination's own.
15. **Queued envelopes in an image** are re-offered to the new worker and decided there.

## `membrane_interaction.py` only

16. **`MembraneProjector`** (`runtime/membrane_interaction.py`) decides in Python which readings to enqueue: `_enqueue` (83) compares the vat's revision with the slot's cursor and pending queue entries and refuses a rewound source (95 to 97), and `_check_route` (56) compares a held route with the worker's current one. These choose what is attempted. The worker decides each envelope that results.
17. **The mesh vats and their stores.** `runtime/mesh.py`, `examples/membrane_vats.py`, the membrane modules and their SQLite stores produce the readings and revisions the projector forwards. None of that state moved. The vat kernel worker they call is the existing stateless one.

## In the same module, off the demo path, not moved

- Demand gates: `_wanted` (331) and `_set_interest` decide when a gate opens or closes its data slot and keep the registration list. `_wanted` reads the listener slots and the grant law from the worker, calls `permit`, and for a closed gate asks about the route its next binding would have, which it predicts as the slot's epoch plus one (344). For a gate's data slot the host bit of request 2 is `_wanted`, not a plain `permit(route)`.
- Residents: `runtime/interaction_machine.py` and the resident worker decide whether a message advances a mounted machine. The slot worker decides only whether the envelope reaches it.
- Viewports: `runtime/frustum_view.py` keeps the ranked display and its revision.
- Guarded writes and custody: requests 7 to 11 are wrapped in `cake/liveStateBackend.py`. No Python caller uses them yet. `runtime/membrane_*.py`, `clock_section_transfer.py`, `generative_mesh.py` and `field_store.py` still decide custody themselves.
