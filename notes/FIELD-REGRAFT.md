# Regrafting a field protocol onto another run

An open field protocol contains more than a list of previous answers. Each value was received at a particular type, after a particular flight returned. A regraft forks that checkpoint onto a second flight. A resident program translates each consumed field while looking at both runs. The new branch starts at the question reached by the translated prefix. The original branch can still answer its own next question.

The two flights must have the same evaluated key, source port, source warrant and reply pulled back to the source. Their destination ports, destination warrants, remote answers, clock words and callback results can differ. Both flights must pass the original conversion check. Matching those four source quantities identifies the question for this operation. The trusted vat also binds the two actual branches and their producers when authorizing a fork. [Flight reconstruction](../cake/fieldRegraftFlightScript.sml)

## What the program sees

The `transport` field contains an ordinary coordinate readout program. For each consumed field the evaluator supplies the following rows, in order.

| Row | Contents |
| --- | --- |
| 0 | Old field value and its zero-based index |
| 1, 2 | Complete old and new return receipts, including both ports, the clock, both warrants and replies, and the callback result |
| 3, 4 | Closed old and new field addresses. A natural has address `[0]`. A ground field has address `[1, root, key]`. |
| 5, 6 | Old and new lexical environments just before consuming this field, with earlier fields newest first |

For example, `{"field":[0,0]}` copies the old numeric value, whereas `{"field":[2,4]}` reads the new clock from the actual destination receipt. Earlier transferred values extend the new environment for the next step. A missing program result stops at that field. A destination protocol that returns too early stops at its first unmatched field. After the old prefix has been consumed, the destination may introduce further fields, return a value, or take a different branch. [Field traversal](../hol/fieldRegraftWalkScript.sml)

## When two regrafts compose

Opening a checkpoint after any successfully transported prefix gives the same remaining computation, ordered evidence requests and absolute failure index as carrying the prefix and suffix together. If a transport stops at index *i*, every preceding field had a defined move, and the machine identifies the condition that failed at *i*. [Checkpoint and first-failure laws](../attic/hol/fieldRegraftSegmentsScript.sml)

Suppose three protocols receive the same historical question through three different flights. A transport that reads the first run's data can be followed by a transport that reads the last run's data. In that case an authored `then` program reproduces the second leg's outcome, including its final grounding obligations and any failure. More generally, a fused program must reproduce the two-stage computation at each field. The intermediate context can carry genuine information: in a checked one-field example, changing only its ground root changes both the final number and the proof demanded for it, while both endpoint contexts stay fixed. Retaining the middle checkpoint makes that information available to the second leg. [Composition theorem and obstruction](../hol/fieldRegraftCompositionScript.sml)

At the worker boundary, the middle run must actually yield an open field checkpoint with the mapped prefix. Under the same scope conditions, a direct regraft to the last run then returns exactly the same words as resuming through that checkpoint, at every final cut. This includes denials after an evidence revocation, ordered missing facts and the complete new checkpoint on success. [Full service composition](../cake/fieldRegraftFusionScript.sml)

## What survives

The worker rechecks the old open checkpoint against its historical cut. At the new cut, it checks the destination flight, every translated field and the next observable question or result. A copied number at a new ground address owes a new ground fact. A fact shared between old and new manifests is usable while it remains live. Merely appearing in the old receipt confers no current authority.

The missing-facts response carries the ordered target obligations, including any formerly shared fact that has since been revoked. When every old obligation remains live, the worker asks only for the still-unfunded difference. If the new obligations hold, the worker returns the mapped values and the ordinary opcode-32 response for the destination. A waiting response carries an editable checkpoint that can receive the next field through the usual protocol. [Admission and least repair](../cake/fieldRegraftServiceScript.sml) · [Portable packet](../cake/fieldRegraftWordsScript.sml)

The source command `regraft-fields` takes an open `archive`, its `historical_facts`, the destination's live `facts`, a `target` with an issued flight, answer and schema, and the field `transport`. In the trusted vat, the historical cut and both returns come from the journal. [Executable example](../examples/field_regraft.py)

## Forking a checkpoint in a vat

A caller names the open field branch, its consumed revision and an immutable root on the custodian. The target is a local conversion branch whose addressed producer has already replied. The vat recovers the issued flight and the actual delivered answer from that branch. The caller supplies the new schema and a program for translating each old field.

```python
child = mesh.invoke(owner, {
    "op": "regraft-fields", "branch": 36,
    "source": {"branch": 30, "revision": 1, "root": 93},
    "conversion": 35, "schema": target_schema, "program": map_reading,
})
```

On acceptance, one SQLite transaction binds the root to the old checkpoint and registers the sibling branch. A failed first attempt leaves both names available. A retry of the same successful operation returns its recorded result. Another sibling can name the same sealed revision after the original branch has advanced. An open sibling accepts ordinary `supply-field` turns and can itself be transferred or regrafted. [Vat operation](../runtime/field_regraft.py) · [Field custody](../runtime/field_store.py)

Run `python3 examples/field_regraft_vats.py` for a three-vat example. The first flight returns 203 at clock 3. A separate sensor run supplies 47, so its continuation asks for a witness at `Ground(13,50)`. The second flight receives 202 from vat 3 at clock 7. Both flights pull their replies back to 202. The transport inspects the two clocks, maps 47 to 74 and owes the target fact `[17,7,74]`. The clock-7 schema then asks for a fresh offset. A second sensor run reads 80 and supplies 81, determining the next address `Ground(17,88)`. The original branch accepts 88 under its own warrant. After restart, the sibling requires its revoked target fact again before accepting 99. To run the two phases separately, give `--capture` a fresh directory and then pass the same directory to `--resume`. The second command needs only the receiving journal. [Three-vat program](../examples/field_regraft_vats.py)

The transported first field retains the old capsule that produced 47, the program that computed 74, and the cut that admitted 74. The newly supplied offset retains its own producing capsule. When the branch travels again, the recipient replays the ancestry from oldest to newest, checking each archived field protocol, each transport, the current prefix and the addressed evidence available at that vat. Known immutable pins fix the recorded program and runs. The first transfer between members relies on the trusted vat carrying its journal contents faithfully. [Ancestry replay](../runtime/field_provenance.py)

## Which predicates descend to a merged checkpoint?

Suppose two open historical checkpoints regraft to the same waiting packet. A predicate on the historical packets has a well-defined truth value on the destination exactly when it agrees on every pair that reaches that destination. This criterion applies to a specified collection of histories. The descended predicate is unique wherever some history reaches the destination. For example, every predicate on the four source words (key, port, warrant, pulled-back reply) descends across every successful open regraft. The proof reads those words from both actual return receipts. [Wire relation](../cake/fieldCheckpointReachScript.sml) · [Predicate descent and source anchors](../cake/fieldCheckpointDescentScript.sml)

An approved reply needs a stronger property. Consider two regrafts whose resident transport reads the destination clock from its receipt.

| | Left history | Right history |
| --- | ---: | ---: |
| Clock read by the original callback | 1 | 2 |
| Field already received | 5 | 9 |
| Original next ground address | (1, 6) | (2, 11) |
| Destination clock and transported field | 4 | 4 |
| Destination next ground address | (4, 8) | (4, 8) |
| Witness admitted at the receiving cut | 41 | 73 |

Both opcode-36 calls produce the same bytes, including the entire destination archive. Both cuts admit a next reply, and the receipt for either successful reply reports clock 4. The predicate “the original clock was 1” has opposite truth values across these histories. The predicate “41 advances this checkpoint” also splits. Each receiving worker accepts exactly its own ground witness. A resident observing only the shared checkpoint cannot choose a number that advances both. [Kernel-checked calls to the CakeML worker](../cake/fieldCheckpointMergeExampleScript.sml)

What would a donor have to supply? Adding `(4,8,9)` to both cuts lets both vats accept 9. A program can still distinguish them by sending 41. HOL4 proves that *every* finite interaction agrees exactly when the shared donation contains both `(4,8,41)` and `(4,8,73)`. This includes residents that choose the next donation or field after reading the whole exchange. [The two regrafts and their least shared repair](../cake/framedAdaptiveMergeExampleScript.sml)

The general criterion compares a regraft’s source and destination at their respective evidence cuts. First compare the typed event and its ordered unpaid facts. If that event asks for a field, pay those facts on both sides and compare which values each vat admits. At a ground address, a value can distinguish the domains precisely when its fact occurs on one side alone and the payment to expose the question has not already supplied it. Each jointly admitted answer leaves two continuations to compare, including after further shared donations. The observer reads typed questions, results and debts relative to each flight’s receipt. A program that reads the raw clock can additionally distinguish the receipts themselves. [Two-cut characterization](../hol/replyAdaptiveCutsScript.sml) · [Application to the CakeML worker](../cake/framedAdaptiveExecutionScript.sml)

When another history reaches an existing observation, any previously admissible common reply must also pass the new history’s field check. The set of uniform replies is their intersection. For a predicate already known to descend, a growing fiber imposes two obligations. Incoming histories must agree with one another wherever they meet, and those reaching an old observation must agree with its previous truth value. These rules compose across successive identifications, including partial maps where some intermediate checkpoints have no predecessor or no successor. [Reachable-image and growth laws](../hol/fieldCheckpointImageScript.sml)

A finite roster also admits a constructive test. Give each archived run a candidate number, name the channels that an observer may read, and supply the desired optional result on each run. If runs with the same readings always have the same result, the compiler constructs a resident readout program. Otherwise two runs with matching readings and different results certify the obstruction. The opcode-35 adapter checks measurements against its sealed chart. In the example, measuring channel 7 as destination clock 4 gives a common readout of 4 for the destination clock and a clash between 1 and 2 for the original clock. Withdrawing that measurement’s fact returns a request for it. [Finite observer compiler](../cake/fieldCheckpointObserverScript.sml) · [Readout example](../cake/fieldCheckpointReadoutExampleScript.sml)

Even retaining all three public rows (original packet, moved fields and destination packet) has a limit. Hold the original run fixed at clock 1 and change only which fact the receiving cut admits for address (4, 8). The three rows still agree byte for byte. Supplying 41 succeeds at one cut and requests its missing fact at the other. Every program restricted to the three rows must return the same observation for these two runs. [History and evidence theorem](../cake/fieldCheckpointReadoutExampleScript.sml)

## A donor forecast that guards the next field

A field resident can ask another vat for a proof about the typed event its continuation will expose. Here the custodian guards revision 1 of branch 36. The program at world 3, root 111 must predict that supplying 9 will expose a natural result of 83.

```python
experiment = {
    "arity": 1, "slots": [{"lit": 9}],
    "event": {"result": {"type": "Nat", "value": 83}},
}
mesh.invoke(3, {
    "op": "publish-field-forecast", "root": 111, **experiment,
    "certificate": {"uniform": {"seed": [0], "branches": []}},
})
mesh.invoke(2, {
    "op": "guard-field-forecast", "branch": 36, "revision": 1,
    "provider": {"world": 3, "root": 111}, **experiment,
})
ticket = mesh.send_field_forecast(2, 36)
mesh.receive_field_forecast(ticket)
receipt = mesh.invoke(2, {"op": "supply-field", "branch": 36, "revision": 1, "value": 9})
```

The question pins the **entire field archive**, requester, branch and revision, donor root, arity, ordered slot terms and expected event. At this boundary `9` and `9 + 0` name distinct authored experiments, even when their certified results agree. The donor may publish a proof template for use across flights, or restrict it to one exact field archive using `field`. The custodian retains the addressed reply. Each consuming transaction reopens its original checkpoint under current facts, checks the ordinary conversion receipt, and runs opcode 38 again. A forecast passes when its uniform descriptor gives the requested event and lists no unpaid facts. Receiving a proof leaves the field revision open. [Proof offers](../runtime/field_forecast_donor.py) · [Custodian guard](../runtime/field_forecast_store.py)

A forecast may project several future inputs. On `supply-field`, the custodian uses opcode 20 to run each slot term at the supplied `filling` of natural numbers, in de Bruijn index order. With one hole, an omitted filling defaults to the submitted value. With zero holes it defaults to the empty list. The first projection must equal the actual submitted value, including when that value came from a capsule. Opcode 32 previews the whole sequence and must reproduce the predicted typed event. The ordinary transition then consumes **one** field. The remaining inputs in the preview still require their own future turns. The transaction journals the producing run when present, donor proof, receiving cut, filling, projected sequence and actual one-field outcome. An exact retry reads the historical receipt. Changing a consumed input or its filling cannot execute a second turn. [Native slot evaluation and preview](../runtime/field_forecast.py) · [Current-cut prediction](../cake/framedFutureGuardScript.sml) · [First-field commit and exact suffix replay](../cake/framedFutureCommitScript.sml)

Sealing an active guard carries its experiment and donor pin. By default, installation and open regraft issue a fresh question for the new branch and archive. A regraft that would finish before the guarded input is refused. Immutable roots sealed before guard registration still describe their original historical snapshots. These protections use the trusted cluster’s addressed delivery and journal. The forecast proves a screen property, the donor receipt records who supplied the proof, and current-cut field admission controls the state change. [Custody and regraft](../runtime/field_store.py)

Run `python3 examples/field_forecast_vats.py` to follow a sensor reading through clocks 3 and 7. Transport maps 47 to 74. At the new checkpoint, choice 9 produces the predicted 83. An independently carried, unguarded copy accepts choice 0 and returns 74. Withdrawing the target reply fact blocks the guarded continuation even though its proof has already arrived. After a restart with the donor offline, restoring that fact lets the custodian spend the guard exactly once. [Three-vat example](../examples/field_forecast_vats.py)

In the two-slot example the proof covers *every* filling of the first hole. The second slot forecasts the token 99 at `Ground(17,7)`. Supplying 81, 137 or 251 on three different branches commits their distinct first fields and leaves the token open. These branches use the uncharted handoff, which requests an addressed delivery to the new custodian even when the field bytes agree. Regrafting to clock 7 changes the bytes the donor must certify. A delayed delivery for revision 1 can recover its spent receipt while revision 2 continues to await its own proof. Run `python3 examples/field_forecast_forks.py` to observe the three branches. [Distributed two-slot example](../examples/field_forecast_forks.py)

## Changing the parameters of a forecast in flight

Suppose a donor certified that two slots, `[var(0), 99]`, lead to the grounded result 99 for every pair of natural numbers. A receiving vat measures a single natural number `x`. It can use that proof if it supplies a program computing the donor's two parameters from its measurement. It can also keep an intermediate coordinate system that another vat introduced earlier.

```python
to_pair = {"arity": 3, "terms": [
    {"add": [{"var": 0}, {"var": 2}]},
    {"let": [{"known": [70, 71, 72]}, {"var": 2}]},
]}
from_sensor = {"arity": 1, "terms": [
    {"var": 0}, {"lit": 5}, {"add": [{"var": 0}, {"lit": 1}]},
]}
mesh.carry_fields(1, 71, 131, 2, 72, chart=to_pair)
mesh.invoke(2, {
    "op": "chart-field-forecast", "branch": 72, "revision": 1,
    "charts": [to_pair], "chart": from_sensor,
})
receipt = mesh.invoke(2, {
    "op": "supply-field", "branch": 72, "revision": 1, "value": 17,
    "filling": [8], "charts": [from_sensor, to_pair],
})
```

Each chart declares its input arity and one `Nat` term per output coordinate. Variable 0 reads the first input. A `let` introduces a new variable 0 in its body. An empty term list supplies a zero-coordinate target. When installing a chart, the custodian checks each term's type under its declared evidence hypotheses with opcode 17. A new stage is prepended to the exact prior `charts` list named by the edit. Supplying a field pins the complete list in execution order, so a delayed submission keeps its original interpretation. [Chart formation and evaluation](../runtime/field_forecast.py) · [Revision and chart checks](../runtime/field_forecast_store.py)

Here `8` gives `[8,5,9]`, then `[17,5]`. Obtaining the second coordinate of the pair requires fact `[70,71,72]`, even though neither donor slot reads it. Withdrawing that fact leaves the original forecast valid. Opcode 20 refuses the second component at the receiving cut and the field stays open. The refusal returns the successful prefix and the outstanding fact triples for the entire chart chain in first-use order. Restoring the fact gives the donor's projected inputs `[17,99]`. Opcode 32 previews both and commits only 17. The next actual field still asks for a witness at `Ground(17,7)`. The journal stores both charts, all three fillings, the projected inputs and the donor's original addressed proof. History reconstruction repeats the calculation at the recorded cut. The chart composition theorem explains why substituting the programs preserves their numerical projections. The separate evidence condition retains the requirements of every intermediate component. [Composition, projection and recutting](../hol/replyExperimentChartScript.sml)

A charted handoff can carry a sealed source offer when the receiver opens the very same field archive and retains the original donor, slot terms and event. Both the donor and its original caller check the receipt against their own journals whenever either is the local vat. Another custodian relies on the trusted cluster's pinned handoff. A regraft that changes the flight opens a fresh donor question for that subject. Run `python3 examples/field_forecast_charts.py` for two handoffs with the donor offline, a comparison of clock 3 and clock 7, a refused supply, and recovery after restart. [Three-vat example](../examples/field_forecast_charts.py) · [Original receipt binding](../runtime/field_forecast_donor.py)

## A cargo handoff with a running callback

A dock desk accepts a dispatch command and publishes the selected depot number `d`. The originating vat feeds that actual output into the first field of a cargo manifest. It consumes a natural number, a lot at `Ground(registry,d)`, and a delivery receipt at `Ground(d,90)`, in that order. The receipt is the return value. A regraft onto a second conversion carries the paid depot field across from registry 13 to registry 17. A parcel holds the sealed field, its regraft ancestry, and the running desk's source, wire state and admitted messages. The new station can open it with the sender offline. [Runnable cargo example](../examples/cargo_handoff.py)

```sh
python3 examples/cargo_handoff.py --capture yard --dock quarantine
python3 examples/cargo_handoff.py --resume yard/cargo.parcel --receiver station
```

| Selected depot | Lot field after regraft | Receipt field | Desk after delivery |
| --- | --- | --- | --- |
| Cold store, 10 | `Ground(17,10)` | `Ground(10,90)` | 210 |
| Quarantine, 20 | `Ground(17,20)` | `Ground(20,90)` | 220 |

The donor recognizes both lots 401 and 402. The receiving station initially recognizes 401. Adding the fact `[17,20,402]` admits a new answer to the *same* displayed quarantine question. Its issued flight, entire paid prefix and two quoted tickets still match byte for byte. After 402 is supplied, the residual asks for a receipt at `Ground(20,90)`. Withdrawing the fact for 402 makes even a poll of this residual report the missing premise. Restoring that fact reopens the callback. The desk refuses the old registry tag 17. Tag 20 delivers the receipt to the control chosen at departure.

`FieldInteraction` opens the existing SQLite vat store. Its recipient supplies a predicate on the whole incoming pairing, a cut of previously authorized resident messages with their issuing controls, and a live route permission. On each fresh field turn the adapter compares the quoted native opcode 32 waiting response and the graph-issued resident ticket. It passes the proposed value through the checked graph route and native resident opcode 3. It then calls the ordinary field store with the same value, original archive and current evidence. SQLite commits the resulting field, resident package and paired receipt together. A debt or refused callback leaves the previous pair in place. A retry of the exact committed request can read its receipt under the receiving replay cut. The field and program interpreters run as CakeML workers. Custody, permission callbacks, persistence and scheduling run in the trusted Python host. The adapter reconstructs the small graph and replays its package on each call. [Joint transaction](../runtime/field_interaction.py) · [Admission, rollback and concurrent retry tests](../tests/test_field_interaction.py)

After the lot has been admitted, a receiving vat can call `capture(branch, root, allowed=rows)` to seal its newly paid field and advanced callback together. A third custodian supplies its own history cut and evidence for the paid lot. It can reproduce the same field words and receives a fresh resident ticket addressed to its own vat and branch. A completed field yields its historical settlement receipt. [Onward transfer through three custodians](../tests/test_field_interaction.py)

For the field worker, `ifw_call_exact` characterizes a successful call by the structurally described reply and containment of its flight and expression evidence in the current cut. The complete waiting or returned words are fixed whenever that support is present. An enlarged cut can admit a previously unavailable input to an existing offer. `ifw_native` relates the word-level interpretation to the translated vat closure. [Native field semantics](../cake/interactionFieldNativeScript.sml)

The paired transition also has a HOL model. `ifg_calls_exact` relates its poll, prepared callback and field result to calls of the two translated closures. `ifg_commit_exact` states when both histories advance. It covers a successful callback preview followed by a field debt. The SQLite fault-injection and concurrent-retry tests exercise the host's persistence behavior at this boundary. [Paired worker semantics](../cake/interactionFieldIngressScript.sml) · [Accounting over a sequence of attempts](../cake/interactionFieldIngressLedgerScript.sml)
