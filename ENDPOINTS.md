# One live turn across forked images

Two crews can open the same cargo order and explore different continuations. The dock can give one crew the exclusive right to settle the order. That right can travel between crews while every fork keeps its historical readings. Run the three-vat example from the repository root. [Cargo proposal and branch setup](examples/membrane_writer.py)

```sh
python3 examples/membrane_writer.py
```

The dock opens a return with `writer={"world": 2, "branch": 20}`. This names the pilot as the holder at generation 0. The pilot delegates to the yard. All members restart, then the yard delegates back to the pilot at generation 2. The pilot's delayed generation-0 proposal is refused. Its generation-2 request settles 72 tonnes with the yard's original citation. Replaying a previously acknowledged operation returns its saved decision. A new operation must satisfy the holder, generation, grant and target checks at the origin. [Origin journal](runtime/membrane_return.py) · [Routed delegation and return](runtime/membrane_router.py)

## When both forks can run

An occupied endpoint has a holder, a generation and a session state. Each consuming turn carries its expected holder and generation. Delegation increments the generation and preserves the session. An accepted input increments the generation and advances the session using the actual input. A terminal residual can still be cited. These rules assume a common origin that serializes accepted turns. The example implements that assumption with an origin SQLite transaction and trusted member routes. A vat that can impersonate another member is outside this model. [HOL4 transition and replay law](hol/endpointCustodyScript.sml)

For two **consuming** logs individually valid from the same board, a common schedule exists exactly when their endpoint footprints are disjoint. In that case every interleaving that preserves each fork's own order has the same final board. On a shared endpoint both would need its original generation for their first use, and even a handoff back to the original holder leaves that generation spent. Copying an immutable past observation uses no turn. Consulting a current grant or a shared target version adds a dependency on that head. In particular, two source openings aimed at the same cargo bay can have different writer IDs and still compete for one target version. [Shuffle and final-board theorems](hol/endpointCustodyScheduleScript.sml) · [Origin settlement checks](runtime/membrane_return.py)

## What a common continuation needs

For a typed resident, its session state includes the current world and the private register that determines how it will react. From an accepted local custody history, `after-audit` recovers the typed inputs that advanced that register and identifies the resumed resident. A delegation contributes no input. Even at identical public offers, identical clicks can lead to different resident behavior when two captures contain different private registers. [Typed audit and button counterexample](cubical/InteractionOwnedTurn.agda)

Sometimes several forks have proposals for **one** future turn, and each wants its own continuation to accept the event that is actually enacted. Fix the current endpoint, the intended worker, one anchor proposal and any family of sibling proposals. Each contains the wire input, its typed resulting head, admission evidence, and a witness for the branch's own condition. Restricting a single joint enactment yields one such proposal per branch. The fiber of this restriction over the saved proposals is equivalent to

```text
current consent × (for every sibling, a path from the anchor event to its proposed event).
```

The paths retain comparisons of the accepted events, including their dependent residuals. The restricted branch witnesses can be recovered by transport along those paths. Current consent contributes a unit value when the intended worker already owns the endpoint. Otherwise the join requires the origin's policy witness for a transfer at the current head. The constructed schedule uses zero or one handoff, respectively, followed by one accepted input. A history reaching a different owner necessarily contains a handoff. Progress requires a live head, an input that its decoder accepts, and the required consent. [Exact join fiber, realization and transfer bound](cubical/InteractionExclusiveJoin.agda)

For a branch carrying an earlier session, `Archived.Matches` compares its old offer to the current offer, transports its saved input, and identifies the residual with the one reached by the origin's actual decoded answer. `SavedForks.graft-every` then takes any sibling's archived finite continuation and produces a prefix of the single resulting live resident with the same eventual world and remaining behavior. This gives each fork a way to inspect its continuation. Further live events still require fresh custody. [Grafting saved continuations](cubical/InteractionExclusiveJoin.agda)

The Python membrane feature assigns exclusivity to one return opening. Its remote copies remain independently runnable. The general HOL4 and Cubical results cover endpoint custody and typed residuals. The correspondence across their encodings and the SQLite implementation has yet to be machine-checked.
