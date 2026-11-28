# Reactive views and portable interaction turns

Run `python3 examples/reactive_view.py --interactive`. Try `click rail` twice, `search Juniper`, then `rail Juniper shuttle at Platform 5`. The counter shows both clicks. The search clears the unmatched headline and the next matching bulletin fills it. Updating the unselected harbor channel leaves the headline alone. Running without `--interactive` exercises the same widget, including restoration from a capture and a fork that withholds rail access.

## Signals, events, and effects

A scoped operation waiting for proof can publish its dependent reply family as a signal. A resident subscriber ranks the actual missing sites and sends an addressed edit back through the graph. The receiving vat checks the chosen site and may ask its pinned proof donor. [Scoped interactions](SCOPED-INTERACTIONS.md)

Every endpoint declares a payload kind and a delivery mode. Text, naturals, booleans, natural-word vectors, provider names and route handles are distinct kinds. Connections require the complete signature to match.

| Process | Input | Output and timing |
| --- | --- | --- |
| Signal source | Host publishes a value or withdraws it with `None` | Sends changed values. A new subscriber gets the current reading when one exists. |
| Event source | Host publishes a payload for each occurrence | Sends every occurrence in order. Attaching begins with the next occurrence. |
| `react` or event-mode `render` | Event | Forwards or formats each occurrence, including repeated payloads. |
| `hold` with `mode="event"` | Event | A signal holding the latest accepted payload. |
| `count` | Event | Starts at zero and increments for every accepted occurrence. |
| `fold` | Event | Carries a typed state. Each row selects the next state from the prior state and event payload. Unmatched transitions keep the state. |
| `switch` | A provider-name signal or event and a typed data input | Reconnects its data input on selection. A repeated selection event issues a fresh subscription, even to the same provider. |
| `match` and `view` | Text signals | Case-insensitive query filtering, then a text patch when the displayed value changes. |

Effects include asking the destination grant, changing a binding, and emitting a view patch. Receiving an event can trigger a binding change. For example, a button can cycle between two live data sources using a portable table.

```python
net.source("cycle", "text", mode="event")
net.node("selection", "fold", kind="text", state_kind="port", initial="harbor",
         rows=[["harbor", "next", "rail"], ["rail", "next", "harbor"]])
net.node("selected", "switch", kind="text")
net.connect("cycle", "selection")
net.connect("selection", "selected", "select")
```

Each `advance()` consumes the FIFO batch present at entry. Emissions and replay to newly attached subscribers wait for the next call. A feedback circuit therefore takes at most one hop per occurrence per turn. Multiple accepted events can produce multiple patches to one view. Clients can apply those patches in order. This scheduling rule does not promise simultaneous multi-input updates.

## When repeated occurrences can be suppressed

Suppose one subscription receives two consecutive equal payloads. Dropping the second is safe for a chosen observation on **every finite history** exactly when, after every reachable prefix and payload, the once-delivered and twice-delivered residents agree on every future observation. The first occurrence is always delivered. This theorem concerns an established stream with a fixed input type and decidable payload equality. Initial replay to a new subscriber and intermediate effects require their own observations. To protect the complete state, choose the state itself as the observation. [Residual criterion, capture and finite diagnosis](../cubical/InteractionOccurrence.agda)

A node holding its most recent payload satisfies the criterion. A button that toggles a hidden latch and a separate button that displays it give a counterexample. From every state, pressing either button once or twice produces the same immediate screen. Pressing inspect after one tap and after two taps always produces different screens. Given that failed finite history, the checked diagnosis computes the skipped tap and its distinguishing inspection. [Hold and hidden-latch panel](../attic/cubical/InteractionOccurrenceScreen.agda)

For a living screenshot, the state consists of the cut and the resident that runs at that cut. A path between screenshots is equivalent to a cut path and a coinductive comparison of offers and reactions over that path. Each reaction determines the cut path at the next step. If cuts form a set, agreement of the observed cut and offer at every future suffices to reconstruct a screenshot path. With higher cuts an independent symmetry at each observation can hide a difference in the running continuations. The Boolean example accepts every compressed surface history and still distinguishes the two screenshots after the same repeated input. [Displayed paths and the higher-cut counterexample](../cubical/InteractionOccurrenceLive.agda)

## Editable cuts inside an atomic event

A resident clock can group an adaptive sequence of UI inputs into one visible event. Its finite method consumes at least one input and returns the state of the next clock. Each reply can determine the next offer, its legal input type, and how long this particular turn lasts. Recording the whole play lets a recipient expand any completed block into the actual native event history. A finite native history parses uniquely into complete blocks and a proper prefix of the next block. The checked parser decides whether the cut falls on a block boundary. At an interior cut it returns the pending clock program at the exact resumed resident. Refining the clock to admit edits at every input leaves exactly one obligation at each newly exposed interior history. The old boundary values, their identifying paths, and the pending clock program at the edit are all retained. This works even when equality of input values is undecidable. [Exact extension of a saved policy](../attic/cubical/InteractionFoliation.agda) · [Clock, frontier and regraft](../attic/cubical/InteractionFoliationClock.agda) · [Parser and boundary classification](../attic/cubical/InteractionFoliationParser.agda)

A second clock can branch on complete plays of the first clock. Compiling the two resident methods into one microscopic clock preserves the selected native prefix, both next clock states, and the entire unconsumed session. The same law holds after any finite number of turns. [Compilation of composed clocks](../attic/cubical/InteractionFoliationCompose.agda)

A review dialog takes a selection, then a confirmation whose type depends on the selected draft. Both branches return to the same lobby and resident. No atomic prefix can stop in review. An archive can still reconstruct the intermediate editor afterward exactly when its report reveals the selection bit. Reopening the editor and changing its displayed confirmation type requires rechecking the old input. When a two-way confirmation is replaced by acknowledgment alone, a previous denial can replay and a previous consent cannot. [Review, selective retention and regraft](../attic/cubical/InteractionFoliationReview.agda)

A shorter report may preserve everything one client needs. For a particular saved policy, each reported value needs one decoder payload that works for every fine history producing it, with the specified transports. A report with no old origin needs a fresh payload. An adaptive handler can recover one source action from either one ordinary input or a two-event donor conversation. If two donor replies produce different source decisions, recording only the first event leaves that report unpaid. [Exact recovery of dependent policies](../attic/cubical/InteractionFoliationRecovery.agda) · [Actual handler receipts and growth](../attic/cubical/InteractionFoliationHandler.agda)

The client's observation type determines how much information can be discarded. Collapsing a two-position switch to “confirmed” preserves every proposition-valued policy and loses the switch setting. Closing a circle-valued dial preserves every set-valued policy on its selected point. An editor that retains the dial can observe winding. An integer-valued reader given an explicit loop can already distinguish one turn from none, although both project to the same loop in the closed dialog. In general, recovery of all policies of a given homotopy level requires exactly that each origin fiber become contractible at that truncation level. Recovering arbitrary dependent programs on all reports requires an equivalence. Restricting the obligation to reports that have been emitted requires an embedding. [Observation levels and the two dialogs](../attic/cubical/InteractionFoliationObservation.agda) · [Sufficient report formats and emitted receipts](../attic/cubical/InteractionFoliationRefinement.agda)

## Which clock changes preserve a live controller?

For one-shot ports, an accepted input settles its whole clock fiber. A controller that can probe 22 and inspect 11 can distinguish two clocks with identical earlier scalar evidence. A resident clock program can still add an independent port or merge a port that has already settled. The receiving vat can decide whether the proposal preserves every permitted future and, when it fails, return a shortest separating probe. [Current-cut refoliation, proof replay and native execution](CLOCK-PORTS.md)

## Receiving an asynchronous reply

`connect(provider,sink,slot)` returns a route carrying all three addresses plus a binding origin and epoch. `reply(route,cursor,value)` queues an addressed response. Acceptance requires that the route still names the active binding, its current grant permits delivery, and its natural cursor exceeds the slot's last accepted cursor. A signal whose value is unchanged can still advance its cursor. A fresh event cursor always represents an occurrence. Duplicate or older cursors are consumed without reaction.

Use a single ordered producer per binding. Graph-generated messages already use FIFO and the producer's monotone revision. An external source should use its own dedicated provider address and monotone cursors. A higher accepted cursor supersedes all lower cursors on that binding. Adapters comparing a fresh read with an outstanding update can use `pending_readings` to inspect queued cursors, including withdrawals. A pending read has not yet passed the grant check.

## Resuming and forking

`snapshot()` captures port programs, state, active bindings, watermarks, pending deliveries in order, and pending view patches. `InteractionNet.resume(image,permit)` supplies destination grants. A fork created with `fork(fresh_origin,permit)` inherits in-flight bindings. Future connections use its new origin. Give independent forks distinct origins when their routes can meet again.

This is a trusted host-state serialization format. A snapshot can already contain data that was delivered before it was captured. Revocation can block a still-pending reply. Erasing a previously displayed value requires an explicit disconnection or an authorized withdrawal. Other graph state does not automatically forget an already accepted value.

The dispatch CLI runs one persistent translated CakeML admission worker for the entire session, including forks and restores. Its first run links the bundled native assembly using the system C compiler. Add `--host` to run the same widget with the Python reference decision. The embeddable `InteractionNet` accepts `admission=` and defaults to the Python decision. See the [routing worker specification and checked scope](../cake/interactionNet.md). HOL4's `interactionNet` theory models addressed admission, watermarks, stale routes and FIFO turn boundaries. The Python UI processes, external policy function, image parser, and supplied fold programs are host implementations. The routing proof does not certify arbitrary source data or the behavior of the complete UI.

Run the graph regressions with `python3 -B tests/test_interaction_net.py`.

## Withdrawing a live query

Run `python3 examples/frustum_interest.py` to follow two viewers sharing a scene. The camera opens the geometry feed. The inspector can keep that same subscription alive after the camera leaves. When both leave, the external source receives a close for its exact registration. It can continue changing its own scene without sending, shading, or queuing geometry for this viewer. An unrelated subscriber can stay live.

```python
graph.source("geometry", "words", mode="event")
graph.demand("lens", "geometry", listeners=("camera", "inspector"))
graph.node("viewport", "frustum")
graph.connect("lens", "viewport")
graph.source("camera", "bool")
graph.connect("camera", "lens", "camera")
```

Each listener is a Boolean signal. At least one accepted true reading and a current data grant open the data input. The external publisher consumes typed, addressed opens and closes with `take_registrations(provider)`. After losing its transport state, it can recover currently active addresses with `active_registrations(provider)`. Source-side culling happens where a publisher observes these registrations. Other inputs to an independently running computation continue on their own schedules.

| What slept | What the receiver can do on wake |
| --- | --- |
| A signal | Read the provider's latest published value. A cleared or changed value is observable. |
| An event listener | Retain its previous fold and accept new occurrences. A separate journal is needed to reconstruct missed effects. |
| A viewport with a registered scene authority | Request a complete frame for the current scene revision, then consume sparse geometry edits. This restores the current display without playing actions during the gap. |

A screenshot saves interest, active bindings, pending registrations and deliveries, and the viewport's per-object visible widths and shaded rows. Same-origin restoration rechecks the destination grants. A named fork negotiates a fresh demand address and leaves the parent's external subscription alone. During idle time a grant change can be applied with `recheck_interest("lens")`. Admission rechecks the grant again at delivery. The receiver can still retain previously accepted data. A present grant reports no history of a revoke-and-regrant interval unless the granting service tracks custody epochs. [Sleep criteria and custody](../cake/interactionDemand.md)

In the example the source orders its two objects first as hidden–visible, then as visible–hidden. Both frames display `[1, 1]`. Inserting the same visible mesh after the first object produces a screen splice at offset 0 for the first scene and offset 2 for the second. The viewport's balanced tree maps a source position to its visible rank and shades the inserted vertices. A missed or divergent revision emits `NeedBaseline` while preserving the previous screen. The registered source can then send a full frame. A request that arrives after closure waits until the next opening. [Rank obstruction in Cubical Agda](../attic/cubical/InteractionDerivativeSplice.agda) · [Ranked viewport implementation](../runtime/frustum_view.py)

The example runs the translated CakeML admission worker. HOL4 characterizes when coalescing a signal or skipping an event gap preserves a chosen reader's observations. The geometry publisher, rank tree, snapshot parser and renderer run in Python. A lineage digest detects inconsistent input from this trusted scene source. Randomized source-splice tests compare the incremental result with full rendering. [Demand theorems](../hol/interactionDemandScript.sml) · [End-to-end tests](../tests/test_frustum_interest.py) · [Rank and rendering tests](../tests/test_frustum_view.py)

## Mounting guarded source

Run `python3 examples/reactive_view.py --mounted --interactive`. The harbor and railway desks are the two states of one protocol. Type `depart`, `save`, `arrive`, then `restore`. The worker compiles a resident table and its private wire into a joint program. Its current offer selects the live bulletin source feeding the screen. The scripted run also exercises an old offer at a repeated desk and a delayed reply to a replaced connection.

A resident row has the form `[label, mode, [[reply_tag, payload_arity, next_pc], ...]]`. Each private wire state holds rows `[inner_label, outer_label, [[outer_tag, inner_tag, next_wire_pc], ...]]`. Reply tags choose the control transition. Each chosen tag fixes the body arity, and the accepted body words remain available for recipient audit. Supply several wires in order from the resident out toward its clients. The initial resident PC is selectable and new wire PCs start at zero.

```python
with CheckedRouting() as routing, CheckedResidentMachine() as resident:
    graph = InteractionNet(permit, admission=routing, machine=resident.exchange)
    graph.mount("desk", DESKS, wires=[DISPATCH])
    graph.source("ui", "words", mode="event")
    graph.connect("ui", "desk", slot="event")
    offer = graph.value("desk")
    graph.publish("ui", reply_words(offer, 501, [4]))
    graph.advance()
```

The full offer begins with the visible label, delivery mode and ordered reply signature. Its receiving graph also records its issue number, node name and issuing origin. Build replies with `reply_words(ticket, tag, body)`. A delayed reply can carry the right label and still refer to an earlier visit to that desk. An inherited offer remains addressable on either fork subject to its grants. After advancing independently, each named fork issues its own tickets. A mismatched ticket, input mode, tag or body arity leaves the resident in place. The graph can still acknowledge that envelope's cursor for transport.

The recipient restores the source and wire stack and replays accepted full messages to recover the joint control. The resulting offer is checked against the saved view. A recipient can additionally pass `machine_cut={"desk": [(compiled_pc, full_message), ...]}` to audit every historical row against its own approvals. A denied row identifies its zero-based offset, compiled control and reason. An empty cut accepts an empty history. The destination independently supplies the current routing grant for still-pending envelopes. The native worker validates the resident grammar, typed messages and finite control steps. Graph names, issue numbers, text rendering, and graph serialization are host mechanisms.

## Passing the running interaction

An occupied socket can receive a package carrying its current program, routing state and admitted replies. Its next reply can expose private state that the current screen hides. [Installation and refinement certificates](RESIDENT-INSTALLATION.md)

For a live protocol whose reachable reply types have canonical word encodings, finite typed histories admit canonical packets at every reachable cut. Conversely, restricting such a history encoding to single replies recovers an encoding for each reachable reply type. Given a damaged stream, the scanner returns the typed prefix, its residual program, and the first unread packet with evidence that it cannot decode at that offer. When two stateful wires are composed, running their byte routers in succession produces exactly the inner packets and the untouched rejected suffix of the fused router, even on malformed input. [Packet theorem](../cubical/InteractionPacket.agda) · [Residual scanner](../cubical/InteractionPacketAudit.agda) · [Wire fusion](../cubical/InteractionPacketRouting.agda)
