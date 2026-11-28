# Portable dependent requests

A living screenshot can leave one vat during a request and resume at another. There are two useful places to interrupt a key conversion. At the first, the machine has checked only a prefix of the two open key presentations. At the second, it has already sent a warrant under the new key and still owes the saved continuation a reply under the old key. A change to the clock or evidence table between those events can be observed by the program.

## Two cuts in one request

The finite key language has an affine interpretation. Its readback starts with the value at zero and then evaluates successive basis vectors. A screenshot stores the number of consumed coordinates and their values. The receiver checks that the saved coordinates belong to both archived terms. A disagreement at an unexamined coordinate remains possible. The theorem `df_cut_suffix_iff` characterizes exactly when an authentic prefix and a successful suffix constitute a complete comparison. [Incremental readback](hol/dependentFrameKeyScript.sml)

Issuing the request pushes its warrant along the selected clock and records the source and destination ports, statement, entire clock word encoding, and both warrant values. The receiving vat supplies the actual answer. Pulling it back and evaluating the archived branch uses both warrants, both reply memberships and the embedded ground evidence of the active source terms. The finite frame computes a duplicate-free request for missing triples. It checks case membership and seams separately from admission. Adding a reply table entry by itself cannot reinstate a revoked warrant. [Warrant and reply equations](hol/dependentFrameWarrantScript.sml) · [Minimum missing evidence](hol/dependentFrameDemandScript.sml) · [Frame actions](hol/dependentFrameScript.sml)

In the dependent source model, specify a midpoint, the key path into it, a lift of the resident's evidence over that path, and the remaining path. Pasting the consumed lift induces an equivalence on spaces of suffix lifts with fixed endpoints. Its inverse recovers the missing side of the cut. This compares the evidence paths themselves. The HOL4 machine separately implements an observable finite clock and ticket action. [Dependent midpoint](cubical/ConversionFrame.agda)

## Repairing a parked return

Run `python3 examples/repair_conversion.py` with a native worker and Candle installed. Use `--directory PATH` to keep the four vat journals. The source archives a partly checked key. At the receiver, a new case follows a swap and needs ground fact `[9,77,501]` to run its callback. The receiver authorizes a third vat to prove that candidate 501 satisfies two local cases. When the outbound warrant `[1,13,101]` is missing, only the receiver can restore it under this rule, even though the donor also holds candidate 101. [Runnable example](examples/repair_conversion.py) · [Candle setup](candle/README.md)

The actual reply 203 arrives after the receiver withdraws the ground fact. The donor produces a proof. The vats restart, and the receiver advances its cut before delivery. It marks the first proof stale, requests a fresh one, and replays that proof with Candle. The callback observes clock 3 and returns the pulled-back reply 202. Its receipt cites the accepted theorem. The receiver’s global fact table still omits the donated triple.

A fourth vat has parked its own return. The first receiver publishes its admitted proof at an immutable root. With the original source and donor offline, the fourth vat asks for cases 12 and 13. Both allow 501, but the published theorem covers only case 12, so the fourth vat stays parked. When it narrows its own rule to case 12, Candle checks the published proof, projects its second case, and verifies the new conclusion for the fourth vat’s branch and cut. The example reports both theorem hashes and the fourth vat’s returned value.

A second parked branch on the fourth vat keeps the enlarged rule intact. It pins the local theorem for case 12 and asks the donor for case 13 alone. Candle projects the old row, adds the newly proved row, and checks their conjunction under this branch’s full rule. The callback returns 202 at the same cut. A third branch whose rule is already covered replays the local proof with all three other vats offline. The output identifies the reused premise, the new premise, and the combined theorem.

## Development ledger

| Question | Evidence to obtain |
|---|---|
| Can a third vat continue the actual request after the issuer leaves? | Compile the HOL4 actions through CakeML, transfer a closed archive, edit a growing family, issue, consume an independently supplied answer, and reopen the journal. Check which input the receiver must trust. |
| Can a resident choose a conversion based on an earlier cut? | Give source scripts named access to archived observations, compositional residuals and an executable elaboration. Relate the intermediate histories, obstructions and outputs of both semantics. |
| When do multiple identifications preserve a predicate or a proof? | Compute forced agreements through the entire history, including fresh cases that later join old ones. Record where a term or an additional agreement is required. |
| Can the *contents* of a growing reply depend on what has already arrived? | Let residents program fields and branches over the preceding reply telescope. Derive the residual and its exact demands after any prefix and relate it to the actual issued request. |
| Which source equations justify compressing a portable frame? | Specify the observer, including routes, editable cuts and admissible interventions. Prove soundness and identify distinguishing contexts for unsafe equations. |
| What survives a change of representation? | Compare source and machine states at each observable cut. Identify the evidence forgotten by each format and the class of programs for which that information can be reconstructed. |

Each line has a distinct operational question. An abstract transport proof can guide the worker interface, while execution of a particular route supplies a witness only for that run.
