# Maintenance offers and delayed settlement

A ship has twelve units. It reserves eight to buy one maintenance plan. A wet-site reading admits the repair quote, which pays actor 3 five units. A dry-site reading admits the inspection quote, which pays actor 4 eight. The ship buys a plan that fits its current panel. Evidence that someone carried out the repair would require a different offer and evidence relation.

Run the two alternatives with the repository's CakeML worker and a configured Candle prover.

```sh
python3 -B examples/maintenance_escrow.py --site wet
python3 -B examples/maintenance_escrow.py --site dry
```

Each run gives the ship and the yard their own persistent SQLite journal. After the first restart, the ship changes its clock to group a shift handover with the original intake and site reading. Its resident transport keeps the first two case proofs and asks the yard for exactly the handover. Candle checks the combined proof. The ship records it at owner tick 10 and stops again before paying. At tick 11, the wet run leaves seven with the ship and pays five. The dry run leaves four with the ship and pays eight.

## Who can claim the reserve

`escrow-genesis` fixes the accounts and their initial balances once. `escrow-reserve` binds a fresh target key to one owner world, resident branch and grant epoch, a payer, a ceiling and floor, an inclusive deadline, an originating history, a group, an anchor, and an issuing world and inventory root. Its immutable quote table maps each eligible witness ID to an account and price. Issue removes the entire ceiling from free funds. The hold competes with every other offer from the same payer for those funds. Retrying the same issue returns the existing offer.

The owner exposes these administrative operations to its trusted cluster. A resident earns a payment through a guarded `regraft` whose value directly consumes the staged `await-common` binder. A literal quote ID, another branch's grant, or a valid proof for a different inventory or anchor cannot redeem it. Authority to edit the clock matters economically. An authorized editor can change the cases that a quote must cover. The offer delegates that choice when it permits this observation of an evolving history.

An eligible fill creates a journal entry `escrow-accepted`. This records the current proof identity, ticket slot, witness, entire claim, and owner time in the same transaction as saving the resident. The source must already be poised to regraft that witness, all ordinary stage demands must be discharged, and its write grant and version must still match. A different proof may replace the accepted receipt through the deadline, including a composite proof for the same quote after a clock change. Re-observing the identical receipt preserves its first acceptance time.

`escrow-clock` advances the owner's monotone settlement clock. A resident's computed foliation cannot rewind it. At publication the owner checks the live continuation, proof, current cut, grant epoch and target version under a writer lock. One transaction debits the hold, credits the payee, refunds the surplus, writes the target, and advances the resident. A timely receipt remains payable through restart and beyond the deadline while it still passes those checks. Even the same witness for a larger fiber needs its new composite receipt accepted on time. Expiry gives everyone a `escrow-release` operation that can return an unclaimed reserve only to the original payer. A still-live timely proof excludes the refund. Revocation permits immediate refund, and a new grant cannot revive the old epoch. The owner or another client must advance the owner clock and submit the release to realize a timeout.

## What HOL4 establishes

The [escrow state machine](../attic/hol/escrowLedgerScript.sml) models a serialized offer and abstract checked receipts. `funds_conserved_trace` preserves payer free funds plus held funds plus addressed payments over any action list. `escrow_terminal_replay` makes both terminal phases absorbing. `timely_ready_survives_delay` proves that a live, timely record defeats an expiry reaper and can still pay. `renew_after_single_case_growth` connects the ledger to `transport_hop` for a fresh case. The new case must admit the old witness and supply its checked response. `escrow_revoked_even_after_regrant` rules out settlement after the captured grant generation is lost. The [process scenario](../examples/maintenance_escrow.py) instantiates those transitions with two world journals and actual Candle events.

The implementation uses a finite published quote relation. A general dependent offer could discover a new `(actor, action, amount)` and prove it satisfies the owner's economic predicate. That would require specifying a proof language for the relation and the ordered effects it can authorize. The existing transfer has one custodian and one local commit point. Multiple independent owners settling an exchange would also need a protocol for their joint commit and recovery. This system assumes trusted routing, storage and owner administration. HOL4 proves the transition model, while process tests exercise the Python, SQLite and Candle integration.
