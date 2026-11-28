# Moving a proof with a living screenshot

A release vat holds a proof that image 23 boots on platforms 11 and 12. Its resident can change the clock that groups those platforms into one deployment decision. With the registry disconnected, it derives a fresh Candle theorem for the new clock from its earlier theorem. Later, history 101 introduces platform 13. The resident asks whether **23** boots on **13**. The registry could have offered 19 for that platform in isolation. Choosing 19 would lose the common witness for the other platforms.

Run `make transport` with the [Candle backend](../../candle/README.md) configured. A registry resident emits an open release program. The recipient supplies its own target key and write authority. Its program reads the checked image to compute its own subsequent clock. At two successive births the registry gets one case table per request, first 13 and then 14. Each request also names the destination scope, which includes the grading and visible event identifiers. The case selection limits proof work. The scope still discloses information about the other platforms.

## Recover the running image

Run the following from the checkout. Capture takes a new directory and closes both vats with the program suspended immediately before its protected write. The middle command independently checks the saved certificate with both vats stopped.

```sh
python3 examples/transport_checkpoint.py capture parked
python3 -m candle.common parked/claim.json parked/certificate.json --save-event replay.event
python3 examples/transport_checkpoint.py resume parked
```

The capture includes the exact case tables sent to the registry in `registry-questions.json`. The resume command starts the owner alone, changes the clock again, carries the proof, and executes the pending write. Running it again reads the committed outcome. Keep an unmodified copy of the directory to explore a different continuation from the same point.

## What composes

For a fixed witness, an archived row identifies the event and its ordered alternatives. At each cut the transport expression reads the current case, previous and current observation, and any cited statements and earlier witness bindings. It returns zero to request a proof, or the donor event ID plus one. Carrying requires an admitted proof for that same event and contract. Culling a row can remove it from the current observation while leaving its proof available for a later return. A resident can use `case.existed` to treat that return differently from continuous visibility. [Resident source and examples](WITNESSES.md)

For each row the receiver replays a projection from a previous Candle theorem or uses the addressed reply for a requested premise. The result is a closed theorem about the **whole current class**. The provider, inventory, branch, anchor and history lineage constrain reuse. Delivery compares the current cut with the issued cut under the owner’s transaction. Reading the binding and exercising its write grant each have their own current checks. [Proof derivation](../candle/transport.py) · [Owner’s selection](../runtime/witness_transport.py)

HOL4's `authored_routes_compose` lets a run stop at a checkpoint and continue from its resulting archive and observation. This gives the same ordered request batches and the same outcome as executing that sequence together, including a failed hop. **Skipping a cut is a different operation.** A detour can ask for a case that disappears before the destination and keep its receipt for a still later return. With a provider offline, a resident that insists on fresh attestation can suspend at a cut another resident crosses locally. The formal model takes source custody, reply availability and the Candle replay verdict as inputs. [Authored route theorem and counterexample](../attic/cake/authoredRouteScript.sml) · [Current-cut admission and use](../attic/cake/transportExecutionScript.sml)

There is also an observable difference when *the same resident* reaches the same cut holding the same theorem on two runs. One run previously visited case 13 and retained its proof before culling it. The other reached the cut directly. Let 13 return and disconnect the registry. The first run can proceed on its archive. The other leaves a guarded hole addressed to the registry. The earlier visit bought a capability to continue offline. [Two runs from a common parked image](../tests/test_live_transport.py)

## Two consumers

**Spatial inspection.** Run `make spatial` and open its loopback URL. Select event 11 at the latest cut and admit platform 13. The action runs against a disposable pair of vats. The scene then displays the returned proof with the next journal frame. To inspect a parked image offline use `python3 examples/spatial_view.py parked/10.sqlite --branch 1 --output atlas.html`. Panning changes the view. To produce a deliberately restricted artifact, add `--allow 11,12` before export. Coordinates are supplied by a layout or assigned for presentation. A camera position grants no authority to act. [Spatial view](../examples/spatial_view.py)

**Maintenance escrow.** A ship with 12 units reserves 8 and publishes two admissible repair decisions. A wet reading selects a 5-unit repair. A dry reading selects an 8-unit inspection. Another shift joins the observation before publication. The yard returns the missing case proof and the owner accepts the complete quote before its deadline. After restart the owner can redeem that timely receipt, pay the named account, and release the surplus. Run `make escrow` or `python3 examples/maintenance_escrow.py --site dry`. HOL4 proves conservation for traces of the escrow model and that terminal decisions cannot spend twice. The executable ledger and regraft share a SQLite transaction in one trusted owner. Claims on independently owned reserves would require an additional settlement protocol. [Escrow model](../attic/hol/escrowLedgerScript.sml) · [Executable ledger](../runtime/escrow.py)

For the viewport export format and owner controls see [Spatial inspection](SPATIAL.md). For the deadline, revocation and refund rules see [Maintenance escrow](ESCROW.md).
