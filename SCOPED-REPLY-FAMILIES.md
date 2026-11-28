# When a scoped operation's reply type depends on its run

Two surveyors send the same clearance. Every word of the outer return agrees, including the addressed caller and provider, argument 7, and result 88. The west surveyor's earlier calibration returned 8. The east surveyor's returned 10. Their common declaration promises a witness of `Ground(31, calibration)`. A client reads the question from its own checked witness. The west client asks for another measurement and returns 89. The east client finishes immediately with 88. [Two-vat executable example](examples/scoped_family.py)

```sh
python3 examples/scoped_family.py
```

## Declare, suspend and eliminate

The survey operation uses this result descriptor in both its declaration and its client's lexical signature.

```json
["Family", "Nat", 0, [
  [41, true, 31, {"journal": [0, "answer"]}, "result"]
]]
```

The carrier is a natural and the edition is zero. Each case consists of an ID, a Boolean guard and three natural-valued expressions. Those expressions determine the root, question and witness that the receiver must check. Case 41 requires the actual returned natural as witness of `Ground(31, answer in journal row 0)`. A handler computes its ordinary carrier value. Returning to the caller additionally requires every active witness to typecheck. Distinct case IDs can request the same fact and share a single outstanding obligation. [Family syntax and evaluation](runtime/scoped_family.py) · [HOL4 specialization to a resident telescope](hol/scopedFamilyTelescopeScript.sml)

Expressions can read the encoded argument, result, a column of the outer receipt, or a column of the journal reached before that return. The journal includes inherited rows and completed nested calls, in chronological order. Carrier types include naturals, booleans and nested pairs. The family language includes natural and Boolean literals, addition, equality and typed conditionals. Scalar conditionals evaluate all three operands under the existing worker semantics. A false case guard skips its three ground expressions. An enabled case reading a nonexistent journal row fails specialization. A well-defined case with an unpaid fact parks the original return. [Field dependence and availability](hol/scopedFamilyLexicalScript.sml)

A client names the performed-reply binder and case ID. The example branches on `{"warrant":["clearance",41,"question"]}`. The fields `root`, `question` and `witness` have type Nat. The field `present` has type Bool and lets the client branch before it reads an optional case. A projection is scoped to its preceding reply binder and the cases in the declaration it compiled against. The archive also retains any additional slots a later edition requires. [Lexical selectors](runtime/operation_program.py) · [Native elimination theorem](cake/scopedFamilyEliminationScript.sml)

## What a growing fiber costs

A later edition may append named cases with the same carrier. The old case IDs, order and source programs are part of the operation's encoded type. The edition number increases even when the appended list is empty. The handle codec checks the full program on import. Two expressions that compute the same witness everywhere can still describe distinct published handles. [Encoding and unfurling the handle](hol/scopedFamilyNameScript.sml)

A custodian can attach a later edition to a parked return using `step-scoped` with the current ticket and an `edition` argument. The original invocation still identifies the earlier binding. The receiving turn checks the original return and the separate authority to strengthen, call and return using the later edition. If facts are missing it records a wait. It emits the wire return only after the new judgment succeeds. [Session implementation](runtime/scoped_family_session.py) · [Scoped return authority](hol/scopedFamilyEditionScript.sml)

In the example, world 72 takes custody of a parked image from world 71. The new case requires witness 89 of `Ground(32,8)`. The current cut already pays the original witness. The child initially asks only for `[32,8,89]`. Next, the receiver supplies that new witness and withdraws the old `[31,8,88]`. The child now asks only for the old one. Restoring both lets it return with the source offline. The original custodian can independently complete the earlier edition. [Durable run, revocation and typed projections](examples/scoped_family.py)

For any fixed reached journal, the outstanding list contains precisely the evaluated active triples absent at that cut, in order of first occurrence. Paying the least such list resolves every case, including repeats. Successive editions charge the same facts in the same order as one combined extension when interim payments are retained. If an active expression has no input, the outcome records unavailable code input. A change to the journal can alter the type and the required facts before funding is considered. [Growth and staged repair](hol/scopedFamilyGrowthScript.sml) · [Cross-journal admission and separating cuts](hol/scopedFamilyCompositionScript.sml)

Cubical Agda gives a proof-relevant version of this same survey. Given a particular paid old western return and its witness, the type of complete later returns that restrict to that particular old one is equivalent to the type of evidence for the new `(32,8,89)` case. The identification retains the old proof. The survey's descriptor words and both reached claim lists compute directly in the formalization. The trusted vat instantiates its fact relation with locally admitted triples. [Survey.new-obligation](cubical/InternalOperationFiniteFamily.agda)

## What is archived and what is judged again

The proof packet includes the complete family source code and edition, eight-word outer receipt, chronological journal and ordered active slots. Opening it against an expected call recomputes the slots and compares the entire packet. A current verdict additionally depends on the local fact cut. The durable checkpoint records the fact reads the turn actually made. Replay reconstructs historical negative answers, admits historical positive answers only with current replay authority, and then judges the next turn against live authority. Possession of a packet does not grant a root or write capability. [Portable subject](runtime/scoped_family.py) · [Checkpoint replay](runtime/scoped_checkpoint.py)

The trusted Python vat handles transport, storage, scoped grants and the order of worker calls. The shipped CakeML worker admits the addressed return (opcode 7), evaluates family expressions (8), and checks the requested ground witnesses (17). A resident can also apply a quoted continuation to the resulting dependent telescope (20). HOL4 proves the combined family verdict equals the source judgment at every input, including unavailable cases and ordered missing facts. It proves the typed callback for that telescope separately. [HOL4/CakeML receipts](cake/scopedFamilyExecutionScript.sml) · [Lexical operations](SCOPED-OPERATIONS.md)

## Asking a donor about a parked return

A receiving vat can attach a `proof_rules` list to its live policy. A rule names the pair `[root, key]`, one donor vat and immutable inventory root, and an ordered list of candidate witnesses for each case label. At a parked return, `Mesh.send_scoped_ground` takes a demanded triple. The owner derives the proof question from every active use of that triple in the reached family, in case order. Two sites that demand the same number can offer different alternatives. The donor must supply that number and a Candle derivation covering both sites.

`Mesh.receive_scoped_ground` fetches the saved offer, replays its closed HOL theorem locally, and checks the receiving image, authority generation and rule again before recording payment. The theorem establishes finite membership and conditional acceptance under the offered predicates. The receiving policy supplies the interpretation of those predicates as permission to pay this Ground. Two sibling payments can arrive in either order. A positive payment can be spent on the next attempt at this same edition. An authority edit, a new edition, or the next committed native turn clears it. Standing facts in the receiver’s policy have their own lifetime. Replay of earlier positive observations still requires the receiver’s historical policy.

Run `python3 examples/scoped_proof_handoff.py` with the Candle backend configured. The owner receives a proof for case 41 and grows the family with a second use of the same triple at case 63. The old payment leaves that enlarged judgment open. The example revokes a rule while a donor reply is in flight, receives two fresh certificates in reverse order across a router restart, and finishes the nested computation with the author and donor offline. The result contains both Candle event digests and the next CakeML call. [Route and receipt](runtime/scoped_ground.py) · [Three-vat execution](examples/scoped_proof_handoff.py)

**Which payments suffice?** For one parked invocation, HOL4 proves that a series of fresh deposits pays the family exactly when there is one locally verified certificate for every distinct missing triple. Each certificate covers every reached case with that triple, in the original case order. Different deposits commute for the family verdict. A partial series leaves the unpaid triples in order of first occurrence. In the checked example, a nested reply and the outer return both produce 7. Case 3 accepts 7 at position 0 and case 8 accepts it at position 1. Both obligations are discharged by one transcript selecting `[0, 1]`, together with successful local Candle replay. [Case selection and partial deposits](hol/scopedDebtAdmissionScript.sml) · [Local replay and worker admission](cake/scopedDebtCandleScript.sml) · [Exact settlement and two-case example](cake/scopedDebtSettlementScript.sml)

**What if the new label asks for the very same triple?** An old donor payment authorizes the cases the donor proved at that image. In `sde_same_ground_new_label`, label 10 accepts witness 7 for Ground(8,4). The new edition adds label 11 at the same Ground with the same requested witness. Its menu admits 8. The old payment clears the old edition, the enlarged edition reports a single missing triple, and a new certificate for 7 fails at label 11. Adding 7 to its menu makes a fresh proof possible. A standing receiver grant for (8,4,7) pays the enlarged family directly. Returning also requires the current binding and the live call and return grants. The scope theorem pins the receiving image and rule by their commitment words. Identifying the corresponding full objects assumes their commitments distinguish the objects being compared. [One-attempt payments and edition growth](hol/scopedDebtCreditScript.sml) · [Scope, replay, and routed release](hol/scopedDebtScopeScript.sml)

## Carrying a checked proof through a later cut

When a client is still waiting, `Mesh.carry_scoped` can carry its settled Candle proofs inside the immutable seal. The seal records the donor pin, original rule, receiving ticket, and custody route of each proof. The next custodian reconstructs the invocation, eight-word return row and reached journal at the recorded revision. It may select that proof while the same occurrence remains parked. A locally edited fork currently starts its own proof history. [Portable origins](runtime/scoped_ground_origins.py)

Suppose case 41 accepts witness 88 of `Ground(31,8)`. A later edition adds case 53 for that same witness and offers the ordered alternatives `[1,88]`. The receiving rule retains the original donor pin and approves both cases. The two calls below project the old proof for 41 and send only 53 to the donor. When all active rows are already covered, the receiver completes both calls with its own process and the carried bytes.

```python
token = mesh.send_scoped_transport(owner, branch, head["ticket"], [31, 8, 88])
payment = mesh.receive_scoped_transport(token)
answer = mesh.invoke(owner, {"op": "step-scoped", "branch": branch, "ticket": payment["ticket"]})
```

Candle replays the source derivations and constructs a closed theorem for the receiver's full table at its own scope. The fixed-witness repair theorem characterizes precisely which rows need new evidence. Equality here includes the label and the entire ordered list of alternatives. For a changed list the donor is asked again, even when it still contains 88. The receiver replays the pending turn under its own grants before it accepts the resulting proof. Only the consuming turn advances the client and spends the live policy state. The receipt exposes the reused labels, the newly requested labels and the replayable proof graph. [Fixed-witness repair and composition](hol/witnessTransportScript.sml) · [Scoped transport](runtime/scoped_ground_transport.py) · [Across independent custodians](tests/test_scoped_proof_transport.py)
