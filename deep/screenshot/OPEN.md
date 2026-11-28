# deep/screenshot: open

Hard items that remain, and what turned out false. "Built" means compiled on the build box, no `cheat`.

## False as first stated (each with its counterexample, built in `hol/live/vatWitness` or `hol/board/boardRun`)

1. *"Frozen and live restores agree until the first event, and differ on it."* False both ways.
   `live_moves_unprompted`: a live restore with a pending message changes its surface with no new event.
   `event_without_trace`: a live restore consumes a new event and shows nothing; only its history differs.
   True statement: `vatLive.still_same` and `first_step_shows` (they agree while no vat has acted; the first
   act of a vat grows a log).
2. *"A capture whose consumed messages were all sent is restorable."* False for arbitrary logs:
   `cyclic_cut_unreachable` (two vats, each log replays alone, every consumed message is in a spool, no run
   produces them). The condition is sufficient only for prefixes of the logs of one real run
   (`cut_reachable` needs `sub J G s` with `s` reachable).
3. *"The surface and the set of consumed messages determine what the interface does next."* False:
   `order_matters`. The journals as ordered lists do (`logs_determine`).
4. *"The picture determines what a click does."* False for the running panel:
   `same_pixels_different_click` (everything ever shown is equal; the same REFRESH reaches a different vat).
5. *A source adopts the latest subscription it receives* (the first board): wrong under reordered delivery,
   found by running it with highest-first delivery. Now: adopt only a greater epoch.

## Open

1. **Cluster refinement (root O9): built for the model, not for the C.** `hol/sys/vatCluster`:
   `cluster_step`, `cluster_refines`, `cluster_refines_from`, `restored_related`, `cluster_complete` (journalling
   nodes with crashes at any step, deduplication by sender and index, acknowledgement by journal entry, any
   delivery order; `related` is a weak bisimulation with crash and replay silent). Left: a network that drops
   (the spool is a durable queue here), vats on different machines while running, migration with messages in
   flight, the machine-level trees (out of memory), and item 4.
2. **Bisimilarity, not reachability.** `cut_reachable` says the restore is a state of the system from which
   the actual state is reachable. "Bisimilar to the original continued from the cut" then needs a definition
   of the original *at* the cut; with `logs_determine` the restore *is* that state, so the statement is
   equality, not a bisimulation. A bisimulation with content needs the machine-level trees (`prune`, out of
   memory) on both sides: not started.
3. **Taking a consistent cut live.** The demonstration stops all three processes and copies. No marker
   protocol is in the CakeML program, and nothing proves that an unsynchronised copy of append-only files is a
   cut (each file is a prefix, so the copy is `sub`; `consistent` and `local` can both fail).
4. **The trusted transport.** `board/board_ffi.c` (spool, link-based deduplication, journal headers) is the
   cluster's `cstep` only by reading. A torn spool file or journal record is handled in C and not modelled.
5. **Frozen restore is defined on the specification machine only.** The running "frozen" is the tool
   `screen` reading spool files; no theorem connects it to `frozen`.
6. **Upgrade (root O11).** `upgrade_then_cut` covers only a new program that replays the old logs to its new
   state: pending messages all survive, and later captures restore under the new code. A new program that
   does not replay the old journal (a state migration, a changed message type, a changed wiring) is not
   treated; that is where "which subscriptions survive" has content.
7. **The display.** `deep/hol/displayProg` is a `vat_tree` program on the same host loop, so the cut theorems
   apply to it as they do to `board_prog`; the instance is not written, and the sources do not speak its
   view-update messages yet. The demonstration's surface is the panel's patches, not composited pixels.
8. **Replay cost and memory.** Restore replays whole journals. Epochs, revisions and click counts are bytes
   with no wrap-around rule.
9. **Liveness.** Nothing says a pending message is eventually consumed.
