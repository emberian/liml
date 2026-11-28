# Observing a parked operation

A resident can inspect the eight-word return of a scoped operation, read the nested calls that led to it, and choose which proof another vat should supply. The owner publishes the parked call as a signal. A subscriber sends a choice back as an event. The call stays suspended while the owner verifies a donor's answer.

Run `python3 -B examples/scoped_interaction.py` with the project's native workers and Candle environment. Two branches display the same return value, 88. One subscriber program chooses three edits on the child. At cursor 1 it adopts the receiver's catalog entry 7. At cursor 2 it requests the newly exposed case 52, which asks for witness 89 at `Ground(32,8)`. At cursor 3, after the graph and program have been restored, it finds the return fully funded and resumes. Revoking the receiving rule prevents installation of an earlier answer. The child completes with both other vats offline and the parent completes independently. [Runnable example](../examples/scoped_interaction.py)

## The offer and the three edits

`reopen-scoped` accepts `"residual":true`. The vat replays the captured invocation under its replay policy. At a family wait it returns the historic claims together with the unique required triples and today's missing triples, in first-use order. A locally verified donor payment applies to this parked edition. Selecting a later edition reopens the judgment using the receiver's standing grants. Two labelled cases may request one physical fact and still authorize different actions. A paid wait has an empty missing list. Spending its continuation takes a further turn.

| Edit | Owner action |
| --- | --- |
| `RequestSite(case_id)` | Look up the case in the owner's current wait, check the grant for that site, resolve the pinned donor rule for every participating case, and send the exact outstanding question. A later `receive_scoped_ground` verifies the returned Candle proof. |
| `AdoptEdition(name)` | Resolve the receiver's advertised name to the complete program. The new edition must strictly extend the original carrier and case sequence. Step the parked branch under that edition. |
| `Resume()` | Retry the pending turn against the owner's current evidence. Missing evidence yields a waiting judgment. |

The edit carries the complete published offer. It binds the world, branch, authority, image, complete family program, return row, nested journal, active sites, current grounds projection and applicable edition catalog. Before dispatch the owner requires agreement with its latest published offer and a fresh replayed reading. An edit from a sibling or from another visit to an identical screen can therefore be rejected. The graph checks routing and cursor admission, the action gate checks the specific selection, and the store compares its current ticket before changing the branch. [Control protocol](../runtime/scoped_interaction_protocol.py) · [Owner adapter](../runtime/scoped_interaction.py)

## Authoring a subscriber

```python
ui = ScopedInteraction(mesh, net, owner, branch, name="survey",
                       editions=[(edition_name, grown_family)], authorize=receiver_gate)
policy = request_policy({"eq": [{"param": "site"}, 52]}, priority={"param": "index"})
clerk = ScopedSubscriber.attach(net, "proof-clerk", ui.view, policy)
ui.bind(clerk.output)

ui.refresh()                 # Replay the owner and publish its current offer.
ui.advance()                 # Admit the signal at the clerk.
clerk.react(kernel)          # Run the authored program and enqueue its selection.
deliveries = ui.advance()    # Receiver checks the addressed command.
```

The policy returns a pair consisting of eligibility and numeric priority. It can read the argument, result, active-case index, site, root, question, witness, active count and missing count. The actual return row followed by its reached journal is available as evidence. The subscriber ranks eligible sites by priority, then by original case order, and emits one request per distinct missing fact. Further `next_site=True` turns can request the remaining ranked facts. Capturing the subscriber and its graph together retains the program and which requests it has emitted. A rejected request can be retried explicitly through the owner interface. [Policy and subscriber](../runtime/scoped_interaction_observer.py)

Use `control_policy(when, priority=...)` to have the same resident choose edition changes and continuations. Its input includes the tagged command (`kind` 0 for request, 1 for adopt, 2 for resume), the local `name`, current and candidate edition numbers, counts of declared and active cases, and the size of the applicable catalog. A request site and an edition can both be named 41. The tag keeps them individually selectable. The resident menu offers resume when all grounds are paid, and `next_action=True` advances to another eligible command at the same offer. [Selector exercise](../tests/test_scoped_subscriber.py)

Two example programs have exact selection rules in HOL4. One selects resume precisely at a paid wait. The other selects an edition name and returns the particular complete extension that name denotes here. Equal-priority ties follow active-site order, then the sorted edition names, then resume. For a ground shared by eligible sites, the worker's scores and original ordinals determine which site may emit the request. The native correspondence covers the whole ranked command list, including failure, at the saved row and ordered journal. The gate then checks the receiver's grant for the chosen action. [Authored rules](../hol/scopedControlPolicyScript.sml) · [Source selection and worker execution](../cake/scopedControlExecutionScript.sml) · [Worker readout of shared grounds](../cake/scopedObserverReadoutScript.sml)

Multiple scoped inlets on one graph share `advance_scoped(*inlets)`. It preserves the order of admitted events and uses each inlet's action grant. The embedding drives refresh and reaction at turn boundaries. Store reads, graph admission and the subsequent owner transaction are distinct operations. An authority change in between can refuse a previously offered action.

## How a change of cut affects the observation

Fix the parked row, journal and edition. Let `required` be the first occurrences of all reached ground triples. If the receiver withdraws a batch of facts and then supplies another batch, retain each member of `required` that was previously missing or was withdrawn, except those in the supplied batch. This computes the exact new debt in order, even when labels share a fact. Two updates compose by keeping the later supplies and those earlier supplies that survive the later withdrawal. Two cuts produce the same debt exactly when they agree on membership of every reached ground. [HOL4 residual and composition laws](../hol/scopedInteractionResidualScript.sml)

The owner implementation currently checks each distinct required triple with the native ground checker at refresh. For an already reached wait, the translated-worker theorem identifies those calls with the residual update and the verdict obtained by re-running the complete family. The interaction gate connects admitted routes to the address and ground checkers. Python, SQLite and the trusted vat transport handle scheduling, storage, and dispatch. [Native residual theorem](../cake/scopedInteractionResidualExecutionScript.sml) · [Gate and translated workers](../cake/scopedInteractionGateExecutionScript.sml)

When the family grows at this return, each old site keeps its original label and ground. Provided all new case computations are defined at the saved row and journal, an old request stays selectable exactly when its ground is absent from the new edition's standing cut. A new clause that tries to read an unavailable journal entry makes the proposed family unavailable. An observer program can still prefer a different site after a successful growth, because it can see the new cases and their number. [Request survival under growth](../attic/hol/scopedInteractionGrowthScript.sml)

## What can a smaller screen preserve?

An interface can show one row per missing fact and still lose information needed to act. Suppose both the argument site and the result site request the same triple. The receiver can allow the former to initiate a request and refuse the latter. Once an authorized request is answered, one proof pays both sites. For the reachable controls of a given offer, grouping them by physical action preserves the result exactly when the receiver's decisions agree within every group. A finite table can implement that grouping when the condition holds. [Site-sensitive example](../attic/hol/scopedInteractionSiteScript.sml) · [Finite-table criterion](../hol/scopedInteractionDescentScript.sml)

Preserving a whole dialogue also requires agreement after each accepted edit. One branch can possess an edition-local donor payment while its sibling has the same triple as a standing fact. Their current menus agree and both permit the same adoption. Only the first branch then owes that triple again. A view that must support future edits has to retain this distinction or consult its owner when the later edition is selected. [Future dialogue and credit example](../attic/hol/scopedInteractionFutureScript.sml)
