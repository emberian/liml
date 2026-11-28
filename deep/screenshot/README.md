# deep/screenshot: what a captured interface is, and what restoring it means

A running interface is several vats wired by messages. This directory says what a capture of one is, proves
what a restore of it gives back, and runs the proved thing: three CakeML processes captured on one machine with
messages in flight and restored on another. Pins and rules are those of `deep/` (HOL4 `a9846ebe`, CakeML
`ed31510b`, no `cheat`). "Built" below means the theory compiled on the build box.

## The objects

- **Vat.** An interaction tree over the four vat calls that follows the journaling discipline (`vat_tree`,
  `deep/hol/node`). For a CakeML program `p` it is `itree_semantics p`.
- **Interface** (`hol/sys/vatSys`). A family of vats indexed by a byte. Every emit of vat `v` is a message; its
  first byte is the destination. `out v` is `v`'s spool, everything it has emitted in order; message `(v,i)` is
  entry `i`. `hist v` is the list of message identities `v` has consumed, in order. `pos v` is `v`'s
  continuation. Steps (`mstep`): the outside injects a message; a vat emits; a waiting vat consumes any pending
  message addressed to it. Delivery is exactly once and in any order. A subscription, a cursor, an epoch, a
  route carried by a button are all state of some vat, so they are in `pos`, and by `minv_step` they are a
  function of the logs.
- **Capture** (`hol/sys/vatCut`). The logs: `(J, G)` with `J v` a prefix of `hist v` and `G v` a prefix of
  `out v`. No continuation is in it. It is `local` when each vat's pair is a point of that vat's own run, and
  `consistent` when every message consumed inside it was emitted inside it.
- **Live restore** (`is_restore`). The state with those logs in which each vat stands where its code stands
  after replaying its history.
- **Frozen restore** (`hol/live/vatLive`, `frozen`). The logs with no continuation: the surface as data.
- **Cluster** (`hol/sys/vatCluster`). The implementation: each vat on a node with a durable journal, a cursor,
  crashes at any step, and a spool transport that drops an emit whose index is already in the sender's spool
  and hands out any message that is in no journal.

## Theorems (built unless marked)

Every reachable state is a replay of its logs (`vatSys.minv_step`, `reach_minv`); steps of different vats
commute (`mstep_comm`, `msteps_slide`).

**Cuts** (`vatCut`).
```
cut_reachable:
  reach roots s ∧ sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒
  reach roots r ∧ msteps r s
cut_inconsistent:
  is_restore roots J G r ∧ ¬consistent J G ⇒ ¬reach roots r
cut_reachable_from:
  minv roots a ∧ msteps a s ∧ (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧
  sub J G s ∧ local roots J G ∧ consistent J G ∧ is_restore roots J G r ⇒ msteps a r ∧ msteps r s
```
With the names removed `cut_reachable` is the Chandy-Lamport theorem (a consistent cut of a run is a state of
some run, between the start and the end of the actual one). It is stated for this machine and proved over
`mrun`, so it holds of any CakeML program with `vat_tree`. `cut_reachable_from` is the form that survives a
change of code.

**Cluster** (`vatCluster`).
```
cluster_step:     (∀v. vat_tree (roots v)) ∧ related roots c m ∧ cstep roots c c2 ⇒
                  ∃m2. (m2 = m ∨ ∃l. mstep l m m2) ∧ related roots c2 m2
cluster_refines:  (∀v. vat_tree (roots v)) ∧ RTC (cstep roots) (cinit roots) c ⇒
                  ∃m. reach roots m ∧ m.out = c.spool ∧ ∀v. m.hist v = MAP FST (c.node v).journal
cluster_complete: (∀v. vat_tree (roots v)) ∧ related roots c m ∧ mstep l m m2 ⇒
                  ∃c2. RTC (cstep roots) c c2 ∧ related roots c2 m2
restored_related: a cluster freshly started on the journals and spools of a state is related to that state
```
The replayed-emit case (`sim_emit_old`) is where deduplication is used: what a restarted node emits again is
what its spool already holds.

**Frozen and live** (`vatLive`).
```
frozen_stays:   msteps a f ⇒ ∀s. a = frozen s ⇒ same_logs f s ∧ f.pos = K Div ∧ s.out usr ≼ f.out usr
still_same:     msteps s s2 ⇒ (∀v. v ≠ usr ⇒ s2.out v = s.out v ∧ s2.hist v = s.hist v) ⇒
                s2.pos = s.pos ∧ msteps (frozen s) (frozen s2)
first_step_shows: mstep l s s2 ∧ (∀m. l ≠ Inj m) ⇒
                ∃v. v ≠ usr ∧ (LENGTH (s.out v) < LENGTH (s2.out v) ∨ LENGTH (s.hist v) < LENGTH (s2.hist v))
logs_determine: minv roots a ∧ minv roots b ∧ a.hist = b.hist ∧ a.out = b.out ⇒ a = b
upgrade_then_cut: upgrade roots2 a a2 ∧ msteps a2 s ∧ (∀v. a.hist v ≼ J v ∧ a.out v ≼ G v) ∧ sub J G s ∧
                local roots2 J G ∧ consistent J G ∧ is_restore roots2 J G r ⇒ msteps a2 r ∧ msteps r s
```
These are short consequences of the definitions and of `minv`; their use is that they fix the answer below.

**The program that runs** (`hol/board`, `hol/shot`). `board_prog` is the translator's output for the HOL
function `board_turn` on the generic host loop of `deep/hol/host`.
```
board_prog_vat_tree: vat_tree (itree_semantics board_prog)
board_live_restore:  reach board_roots s ∧ sub J G s ∧ local board_roots J G ∧ consistent J G ∧
                     is_restore board_roots J G r ⇒ reach board_roots r ∧ msteps r s
board_emits_fold:    reach board_roots s ∧ v ≠ usr ⇒ s.out v ≼ board_run board_s0 (recs s.out (s.hist v))
same_pixels_different_click (boardRun): two user stories of the panel after which everything ever shown is
                     equal, and the same next click sends its message to a different resident
```

## What a screenshot preserves

A frozen restore keeps exactly the spools: everything every vat has said, including everything shown, and
nothing else. It agrees with the live restore on every observation that reads the logs at the capture, and
keeps agreeing for as long as no vat takes a step of its own (`still_same`); the first such step is visible in
a log (`first_step_shows`). What a click will do is not in the picture (`same_pixels_different_click`) and not
in the picture plus the set of consumed messages; it is in the journals as ordered lists (`logs_determine`).

## False as first stated

See `OPEN.md` for the list with the counterexamples.

## Layout

| Path | Contents |
|---|---|
| `hol/sys` | `vatSys` (the specification machine), `vatCut` (cuts), `vatCluster` (journalling nodes). |
| `hol/live` | `vatMachine` (a vat from a pure turn function), `vatLive` (frozen, live, upgrade), `vatWitness` (counterexamples). |
| `hol/board`, `hol/boardc` | The dispatch board: turn function, translation, hosted program, in-logic compilation. |
| `hol/shot` | The cut theorems for `board_prog`. |
| `board` | Trusted C transport, tools, the cross-machine demonstration and its record (`DEMO.md`). |
| `dev` | Build-box scripts: `hm.sh`, `hmtail.sh`, `ihol.sh`, `st.sh` (step one proof and show the failing goal). |
