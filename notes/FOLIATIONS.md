# When a resident changes the clock

Run `make refoliate`. Two release builders each know that image 41 passed the ABI check at toolchain root 81. Each has issued an ordinary question and is waiting for its answer. In that interval the owner publishes history 101 as a child of history 100. A newborn platform now requires exactly the same check on image 41 at root 82. Both toolchains return 37. The distinction that matters is **which toolchain answered**. [Executable three-world example](../examples/refoliate.py)

## Programming the cut

One clock resident asks a third world for its calendar. Its next instruction computes a new rank for each event. The following is executable source with row 0 bound by that earlier query.

```json
{"refoliate": {
  "target": 1, "history": 101, "level": 1, "cite": [0],
  "rank": {"if": [
    {"eq": [{"event": "site"}, 2]},
    {"field": [0, "answer"]},
    {"event": "previous"}
  ]}
}}
```

The program retains the previously accepted rank at other sites. A newborn starts with its published base time. The owner checks the entire candidate grading before changing the view. Each event must have one rank, and every causal edge must strictly increase rank. A **cut** takes all events with rank at most the selected level. A **leaf** takes exactly that level. Selecting a group within either gives the fiber seen by the builder. Causal closure applies to the whole cut before group selection.

The second clock in the example travels as source. Its issuer binds the calendar reading with `emit`. Its recipient plants it, fills its open target, and runs it. To authorize an editor of another branch’s staged proposal, the custodian issues `{"op":"allow-observer","branch":2,"editor":102}`. This permission matters because an editor can shrink a universal obligation all the way to an empty fiber. The proposal fixes its group, quantifier and choice of cut or leaf. The editor chooses its clock, level and optionally a descendant history. The waiting builder keeps its original pending question and the snapshot it cited at staging. [Source checker](../runtime/language.py) · [Owner protocol](../runtime/foliation_store.py)

**Which pasts can a program select?** Given any finite history with a valid starting clock and visible event IDs, every cause-closed subset is the cut of some resident expression. Conversely every accepted program cut is cause-closed. The witness compiles a finite ID/rank table to ordinary equality tests and conditionals. Finding the desired subset is a separate problem. A single expression can also give incomparable cuts of the same graph when its prior answers differ. A strictly increasing change of time units, evaluated at the correspondingly changed level, preserves the entire ordered fiber for either a cut or a leaf. [Authored clock adequacy and expressivity](../attic/cake/foliationExecutionScript.sml) · [Calibration](../hol/observerCalibrationScript.sml)

The publisher accepts new events while preserving all old payloads and all edges entering old events. Consequently even a path with several new links cannot introduce a new ancestor for an old event. An old causal cut remains a valid past in a descendant history. Re-evaluating a clock on that descendant can expose a different past. [History extension](../attic/hol/historyExtensionScript.sml)

## What the old evidence buys

Write `D` for the demands selected by the current observer and `E` for the statements admitted at this branch. A demand pins producer, root, method, argument and expected answer. A statement also retains its original caller, branch and delivery slot. Those three fields identify the receipt. Its five remaining fields identify the claim it can discharge.

| Staged promise | Exact condition at the new view |
|---|---|
| A particular receipt still witnesses a live claim | Some selected member demands its five-field claim. Two distinct events can use the same receipt. A receipt outside the new fiber remains evidence about the historical view. |
| Some member is covered | At least one current demand has a witness in `E`. A single surviving witness suffices after growth. An empty fiber fails. |
| Every member is covered | The residual is `{d ∈ D ∣ no e ∈ E matches d}`. If the old fiber was fully covered and evidence is retained with the same acceptance rule, only newly exposed, unsupported demands remain. An empty fiber passes. |
| One response must work for all cases an observer identifies | In every observation class there must be a common acceptable witness consistent with its pinned historical choices. Two hidden Boolean cases can each have a witness and still require opposite replies. |

The first three rows have concrete counterparts in the ordinary evidence worker. The fourth has a finite executable instance in [guarded common-witness holes](WITNESSES.md). A peer searches a sealed inventory for an output that satisfies the whole class. The HOL choice principle used by the general observer-section theorem supplies a mathematical existence result. The finite program gets its candidate through an actual request. The more general cache theorem identifies exactly when old discharge decisions can be reused after the acceptance rule itself changes. [Concrete receipt and residual theorems](../hol/observerRepairScript.sml) · [Changed acceptance and observer sections](../hol/fiberEvidenceScript.sml)

In the release example the historical universal remains supported at history 100. The new universal owes one report, from toolchain 82. The existential builder can already commit. The example driver requests the outstanding evidence explicitly. That request goes to the actual producer and follows the ordinary addressed reply protocol. A known contrary answer to a pinned question is reported separately from an outstanding question. A reply that arrives after another clock change is kept and tested against the current demands.

Obend’s `serves_insert_of_run_iff` asks a stronger question about a particular suspended computation. Given its recorded output and agreement on retained copies, does the newborn accept **that same output**? The builder’s universal permits different receipts at different platforms. A resident that must choose one binary for all platforms needs a common acceptable output per distinguishable situation. The observer-section law above expresses that extra constraint. [Obend’s tracked-fiber development](https://github.com/emberian/obend/blob/abaf58738e98b100d251a52fe79a9009baa11df4/lean/Obend/Repair/TrackedFiber.lean)

## What gives the write authority

`stage` captures the owner, actor, target key, grant epoch and object version. At `regraft` the owner reads its current grant, version, selected demands and admitted statements under one SQLite writer transaction. The worker computes the evidence condition and admission decision. A successful write stores its concrete clock, selected claim and actual citations together with the new version. Each policy change advances the epoch. After a revocation, any sequence of subsequent grants or newly learned facts still leaves the old token spent. A fork can retain a parent’s evidence while lacking its authority to write. [HOL admission law for the two worker calls](../attic/cake/foliationAdmissionScript.sml) · [Revocation across subsequent policy changes](../attic/hol/foliationSettlementScript.sml) · [Crash and concurrency tests](../tests/test_guard_journal.py)

Breadstuffs’ two-fork settlement test illustrates a finer-grained effect. Disjoint field edits can still merge while a capability revoked at the live tip drops out of the proposed conferral. Here the unit of settlement is one guarded target. Its entire proposed write depends on one grant generation. Transporting a batch with several independently authorized effects would need to identify which effects can still commit together. [Breadstuffs’ settlement fixture](https://github.com/emberian/dregg/blob/f45ef0ba5d309ff12f0da7564a662e7b02a37d9c/starbridge-v2/tests/stitch_pair_settlement_sound_production.rs)

## Scheduling a buffered write across a policy input

A stopped `IWindow` can hold a ready, proof-bearing write while an upstream authority edit waits to be consumed. A downstream-first scheduler attempts the write immediately. An upstream-first scheduler applies the policy edit, advancing the target grant epoch, then tries the same job. Both schedules retain the untouched input tail and append their result to the deferred FIFO. A successful result includes the job, prior object state and read-set receipt checked by the existing exchange gate.

`ba_observer_exact` classifies the adjacent interchange. A reader of issued commands sees the same job. A reader of payment and its receipt sees the same result exactly when both gates reach the same decision. A reader of the checked grant epoch sees the same result exactly when the edit addresses a different object. `ba_buffered_write_revoked` evaluates an existing job that writes 23 at version 1 in downstream-first order and returns a refusal with the original value and version in upstream-first order.

`ba_poll_through_ready_fifo` extends the full-state criterion to every finite ready batch. The policy input may cross the whole batch exactly when every job targets another object, including jobs whose own checks fail. Reads and writes among the jobs may overlap. Their order stays fixed. `ba_batch_command_survives` proves equality of the command projection even when the finer readouts diverge. [Buffered authority and scheduler exchange](../attic/hol/bufferedAuthorityScript.sml)

A receiver can pass every bounded planning horizon and still fail the open handoff. In `bufferedAuthorityHorizon`, it must pin a nonrenewable lifetime before its peer chooses how many ticks to wait. One operational tick revokes the grant upon crossing expiry. `bh_check_at_any_delay` proves that the held write passes exactly while its original gate passes and the elapsed delay stays within its lifetime. Each horizon admits a lifetime covering the entire horizon. `bh_no_compatible_prefixes` proves that choosing one at every depth cannot both preserve the previously pinned root and cover every delay. The pending write consequently returns its checked receipt at epoch 6 or an explicit refusal at epoch 7. [Warrant expiry across unbounded handoff](../attic/hol/bufferedAuthorityHorizonScript.sml)

## Where Candle enters

HOL4 defines the source semantics and proves the decision procedures. The translator produces the CakeML closures executed by ordinary vat turns. After deployment, a recipient can ask Candle for a proof about specific observations. Run `python3 examples/refoliate.py --repair-request release.json` to capture the growing fiber. On a configured Candle host, `python3 candle/repair.py release.json --save-event release.event` replays it. The input consists of targets, admitted rows and a claimed residual. Candle proves that the residual is exactly the missing set, and that supplying evidence for it suffices under the stated premises. The receiving adapter controls the proof language and pins the definition context. The mapping from these JSON fields to HOL terms is implemented in Python. [Replay and profiles](../../candle/README.md)

Two OpenTheory proofs can travel to a third party. One proves composition of predicate pullback. The other proves that, when two reads jointly reconstruct a section and its carried read already agrees with a target, agreement of the whole section is equivalent to agreement on its fresh read. HOL4 and Breadstuffs’ Lean importer independently replay both proofs. For the archived repair in which argument 12 has a stale root, Lean derives that a supplement completes the quantified obligation exactly when it contains the root-4 key. Both kernels decide that the supplied supplement suffices and reject articles with substituted conclusions. [Cross-kernel replay](../candle/articles)

In a distributed live image, a theorem value should carry a checkable derivation or replay recipe, its sequent, and its logical context. Using it to act also requires connecting its premises to journal evidence at the selected world, root and cut. The owner then checks live authority at settlement. The implemented vat trusts the cluster for custody, history publication, and SQLite transactions. Its translated decision kernel and independent Candle replays cover the mathematical decisions described here. Transport of an arbitrary effectful continuation through a change of observer remains open.
