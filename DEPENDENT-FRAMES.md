# Portable dependent requests

A living screenshot can leave one vat during a request and resume at another. There are two useful places to interrupt a key conversion. At the first, the machine has checked only a prefix of the two open key presentations. At the second, it has already sent a warrant under the new key and still owes the saved continuation a reply under the old key. A change to the clock or evidence table between those events can be observed by the program.

## Two cuts in one request

The finite key language has an affine interpretation. Its readback starts with the value at zero and then evaluates successive basis vectors. A screenshot stores the number of consumed coordinates and their values. The receiver checks that the saved coordinates belong to both archived terms. A disagreement at an unexamined coordinate remains possible. The theorem `df_cut_suffix_iff` characterizes exactly when an authentic prefix and a successful suffix constitute a complete comparison. [Incremental readback](hol/dependentFrameKeyScript.sml)

Issuing the request pushes its warrant along the selected clock and records the source and destination ports, statement, entire clock word encoding, and both warrant values. The receiving vat supplies the actual answer. Pulling it back and evaluating the archived branch uses both warrants, both reply memberships and the embedded ground evidence of the active source terms. The finite frame computes a duplicate-free request for missing triples. It checks case membership and seams separately from admission. Adding a reply table entry by itself cannot reinstate a revoked warrant. [Warrant and reply equations](hol/dependentFrameWarrantScript.sml) · [Minimum missing evidence](hol/dependentFrameDemandScript.sml) · [Frame actions](hol/dependentFrameScript.sml)

In the dependent source model, specify a midpoint, the key path into it, a lift of the resident's evidence over that path, and the remaining path. Pasting the consumed lift induces an equivalence on spaces of suffix lifts with fixed endpoints. Its inverse recovers the missing side of the cut. This compares the evidence paths themselves. The HOL4 machine separately implements an observable finite clock and ticket action. [Dependent midpoint](cubical/ConversionFrame.agda)

## Reopening a partly received reply

Run `python3 -B examples/field_handoff.py`. A resident supplies the first field from a sensor run. Its value is 47, the conversion callback returned 13, and the archived clock is 3. The authored schema computes its next field as `Ground(13, 47 + 3)`. With the sender offline, the receiver opens the same question. Supplying 88 reports the missing fact `[13,50,88]`. Restoring that fact admits 88. Retrying the settled turn returns its original receipt. [Two-vat handoff](examples/field_handoff.py) · [Field journal](runtime/field_store.py)

What does a new cut have permission to change? Fix the issued flight, its actual answer and a successful historical return. For *any* new fact table, HOL4 proves an exact alternative. If the underlying conversion now owes facts, opcode 32 reports those missing facts. Otherwise the reply program runs with the original clock, pulled-back reply, warrant, source port and callback result. The theorem applies when the new cut removes old facts and adds unrelated ones in the same transition. A resident that explicitly changes the flight can expose a different clock to its continuation. [Receipt stability](hol/replyProtocolRecutScript.sml) · [Canonical packet](cake/replyProtocolPinnedScript.sml) · [Translated worker](cake/replyProtocolRecutExecutionScript.sml)

Once the flight succeeds, the remaining checks come from two places. Each previously consumed ground field contributes its membership, and the next term or type can itself cite a fact. For example, a schema can accept the number 7 with no premises and then return a known ground value 501. Withdrawing that value’s premise leaves the entire input prefix admissible while the return stays parked. The observable next event is available exactly when the current cut contains its complete recorded support. [Exposure theorem and counterexample](hol/replyProtocolExposureScript.sml)

A committed settlement has a cut stamp. Journal retries retrieve that historical outcome. A live judgment requires calling the worker with a fact table. The trusted custodian records which remote vat supplied the original answer. The HOL4 packet theorem starts with a fixed flight and answer. [Custody and replay](runtime/field_store.py) · [Reply journal](runtime/conversion_replies.py)

A field regraft uses a second, independently answered flight. A resident program can inspect both clocks and both field types as it translates the received prefix. The new branch inherits the measurements' provenance and acquires its own remaining obligations. [Regrafting onto another run](FIELD-REGRAFT.md)

## Repairing a parked return

Run `python3 examples/repair_conversion.py` with a native worker and Candle installed. Use `--directory PATH` to keep the four vat journals. The source archives a partly checked key. At the receiver, a new case follows a swap and needs ground fact `[9,77,501]` to run its callback. The receiver authorizes a third vat to prove that candidate 501 satisfies two local cases. When the outbound warrant `[1,13,101]` is missing, only the receiver can restore it under this rule, even though the donor also holds candidate 101. [Runnable example](examples/repair_conversion.py) · [Candle setup](candle/README.md)

The actual reply 203 arrives after the receiver withdraws the ground fact. The donor produces a proof. The vats restart, and the receiver advances its cut before delivery. It marks the first proof stale, requests a fresh one, and replays that proof with Candle. The callback observes clock 3 and returns the pulled-back reply 202. Its receipt cites the accepted theorem. The receiver’s global fact table still omits the donated triple.

A fourth vat has parked its own return. The first receiver publishes its admitted proof at an immutable root. With the original source and donor offline, the fourth vat asks for cases 12 and 13. Both allow 501, but the published theorem covers only case 12, so the fourth vat stays parked. When it narrows its own rule to case 12, Candle checks the published proof, projects its second case, and verifies the new conclusion for the fourth vat’s branch and cut. The example reports both theorem hashes and the fourth vat’s returned value.

A second parked branch on the fourth vat keeps the enlarged rule intact. It pins the local theorem for case 12 and asks the donor for case 13 alone. Candle projects the old row, adds the newly proved row, and checks their conjunction under this branch’s full rule. The callback returns 202 at the same cut. A third branch whose rule is already covered replays the local proof with all three other vats offline. The output identifies the reused premise, the new premise, and the combined theorem.

## Related constructions and open boundaries

| Construction | What can be inspected |
|---|---|
| An intervention during key comparison | The receiver can transfer an honest prefix before comparing the remaining basis coordinates, acquire new callback cases, and choose its corresponding continuation. [Runnable handoff](examples/halfway_conversion.py) |
| A resident chooses its next conversion | The resident reads two archived offers. Replacing an idle clock by a swap changes the reply traced back through the saved continuation. [Conversion scripts and semantics](CONVERSION-SCRIPTS.md) |
| A change of coordinates merges candidate replies | The resident collects named observations. The inverse fiber identifies exactly which archived replies agree with all received positive readings. Finite interview synthesis has explicit domain and channel assumptions. [Coordinate semantics](COORDINATES.md) |
| A partial reply changes its admissible future | The protocol observer sees the next address, returned value or ordered missing facts. Two fact tables suffice to distinguish two descriptions at a fixed input prefix. Comparing schema bytes or route journals is a stronger observation. [Observation theorem](hol/replyProtocolObservationScript.sml) |
| A proof or program crosses a higher transport | Cubical paths retain evidence at intermediate images. The HOL4 worker separately certifies observable word-level execution. A general refinement connecting every such higher path to the native worker remains open. [Higher conversion language](HIGHER-CONVERSIONS.md) |
