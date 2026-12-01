# Netstore: interlinked journals, and capabilities across machines

Every vat already is an event log (its journal), every message already has a name
(sender, index of the sender's spool), and `vatCluster` already says journalling nodes with a
spool that drops repeats refine the multi-vat machine. This layer makes many machines' logs one
durable, shareable structure and carries capabilities over it. Code: `netstore/`. The device it
needed: `machine/core/src/logdev.rs` (port 10).

Status words. **Runs**: executed on arm64 macOS with the tests named. **Built**: accepted by HOL4
on hbox. **Designed**: this text only. Section 10 lists each.

## 1. What was read, and what was taken

Read in full or in the named parts (2026-12-01): the OCapN draft CapTP, Locators and Netlayers
specifications; Cap'n Proto `rpc.capnp`; Agoric SwingSet `delivery.md`, `garbage-collection.md`,
`vat-upgrade.md`, `comms.md` and swing-store `swingstore.md`, `transcriptstore.md`, `snapstore.md`,
`data-export.md`; Waterken's home, upgrade and web-key pages; the Scuttlebutt protocol guide;
RFC 6962; Hypercore's README and DEP-0002; the Matrix room v11 and federation specifications;
Kleppmann and Howard, "Byzantine Eventual Consistency" (arXiv 2012.00472); Almeida, Baquero and
Fonte, "Interval Tree Clocks" (sections 1 to 4); Kafka's design and log documentation.
**Not re-read** (sites unreachable; what is said of them is from memory and marked so): E's
CapTP and Pluribus pages, the KeyKOS checkpoint paper, the EROS SOSP paper.

| System | Gets right | LIML already has it as | Taken | Refused |
|---|---|---|---|---|
| E CapTP, Pluribus (memory) | references as the only authority; four tables per connection; promise pipelining; a vat identified by its key | facet tables; reply slots that are references | the table-per-peer shape at an untrusted boundary | live references that break on partition |
| OCapN CapTP | handoff as give and receive certificates with a replay counter; gifts that may arrive in either order; `op:gc-exports` with a wire delta | (sender, index) already removes repeats | deposit and withdraw, waiting when the withdrawal is early; the wire delta | the session over an ordered reliable channel whose end breaks every promise; signatures (no public-key device) |
| Cap'n Proto RPC | the levels; Provide/Accept; embargo for order after a promise resolves | `seq` per reference | Provide with the recipient named, so no bearer token | the Disembargo round trip: a message can name the message it must follow |
| SwingSet | vats as deterministic replay of a transcript; c-lists in a kernel; spans between snapshots; export data whose hashes make an import checkable; "informed" GC by sequence number | journal, `rturn`, facet table, `Ctl.snapshot` | spans = segments, the head cell = export data, positions in a log for GC | no replay across upgrade (here an upgrade is a journal record); comms that only proxies a third party |
| Waterken | a turn is a transaction; durable promises | `g3jput` before acting; the store's idempotent PUT | nothing new | references as secret URLs |
| KeyKOS, EROS (memory) | the whole system checkpointed; capabilities persist | a cut of journals and spools | a snapshot is bound to its journal position | effects after the last checkpoint lost on restart: here they are held and released once |
| Scuttlebutt, Hypercore | one writer per log, each entry naming its predecessor's hash; replication by "I have n"; a fork is fatal and detectable | one writer per journal | HAVE as (count, head); fork = two heads at one count | signatures per entry; no truncation |
| Certificate Transparency | domain-separated hashing; a head commits to a prefix; two heads for one size prove misbehaviour | | the 0/1/2 prefixes; fork evidence kept | the Merkle tree (a chain is enough until someone needs a proof about one record of a long log) |
| Git | content-addressed objects naming their parents | | segments named by their hash, naming the previous | |
| Matrix | an event names several parents; missing parents are fetched | a delivery record names (sender, index) and carries the frame | the causal DAG | state resolution: there is no shared mutable state to resolve; each log has one writer |
| Vector clocks, ITC | causality without a global clock; ITC forks and joins identities | a cut is a vector of lengths | the vector of (count, head) is the version vector | ITC ids: vat ids are spawn paths and never retire |
| Byzantine eventual consistency | accept an entry only with all its predecessors; heads, then what is missing | | replica takes record i only holding i records | Bloom filters: counts suffice for chains |
| Kafka | segments, offsets that never change, retention by segment | spool indices never change | seal by count or bytes; truncation by whole segments | a leader |

## 2. Logs and links

A log is (kind, vat): kind 0 the journal, 1 the spool. `nsLog`:

```
genesis (k, v) = sha256 (2 :: k :: enc_vid v)
link h e       = sha256 (1 :: h ++ sha256 (0 :: e))
head 0 = genesis;  head (n+1) = link (head n) (record n)
```

A journal record that delivers a message is `1 :: enc_vid sender ++ enc_num index ++ frame`: it
names its cause by (log, position) and carries the bytes, so the hash of the cause is implied.
The events of the system are the records of all logs; the edges are "next in its log" and
"this delivery consumed that frame". That is one causal DAG. A **cut** is a prefix of every log;
it is consistent (downward closed) exactly when every delivery in a journal prefix finds its frame
in the sender's spool prefix: `vatCut.consistent`, plus equality of the bytes. `cut_faults` decides
it from the bytes and names each violation. Whether a spool prefix is the one its journal prefix
produces (`vatCut.local`) is not decidable from bytes; it is checked by replay, which is also the
only check worth anything on a cut from someone else's machine.

A **moment** of a vat is (vat, n, head n): `(ref Ctl, n)` of LANGUAGE.md 13 with a commitment.

## 3. Storage

Hot: the machine's own log files. Sealed: every 16 records or 256 KiB a **segment**
`ns/seg/<hash of its bytes>` is PUT (log, start, head before, name of the previous segment,
records), then the **head cell** `ns/log/<j|s>-<vid>` is SET to (count, head, last segment). PUT is
idempotent and the two commands are in that order, so a stop between them repeats the same
segment. `segs_ok` checks a run of segments from the genesis. A **snapshot** record binds an image
to (journal position, journal head, spool length, spool head).

Truncation, stated (`may_archive`, `may_forget`, `spool_may_drop`): records leave the hot log when
sealed; they are forgotten only below a snapshot that this machine checked by replay, and only
when nobody it serves needs them; spool frames only when acknowledged by their receivers and
below the sender's snapshot. Forgetting moves trust from "replay from the start" to "this
snapshot was checked once"; the head still commits to what was dropped. **The device cannot yet
drop the front of a log, and nothing calls these rules.**

## 4. Replication

`ns_step` (nsSync) is the whole replicator: a function from a device record to commands. Three
messages, each a statement that stays true: `HAVE log n head`, `WANT log i offset k`,
`DATA log i total offset bytes`. A replica takes record i only when it holds i records, bytes
only in order, and gives whole records to the log device, whose APPEND answers appended / same /
differs / gap. It journals nothing: its memory is the logs and the store.

**Delivery between machines is replication of spools.** Machine B holds a replica of A's
`out/<vid>.g3s`; the vat link reads it like any spool and delivers by (sender, index). There is no
second transport, references are unchanged (vat, facet, epoch), and exactly-once is the existing
rule. Journals are replicated to `rj/` for durability and for moving a vat.

Any holder serves any log, so a machine cut off from the writer catches up from a third. A machine
back after a week sends HAVE and pulls. Two heads for one count is a **fork**: the log is frozen
at that holder, still announced and served, and the evidence kept in `ns/fork/`. A writer that
finds a peer holding more of its own log than it has is told so (it lost a suffix); recovering a
journal from a replica before the vat runs is designed, not built. The MAC on the wire answers
forgery; the chain answers divergence, damage at rest, and whether a cut is one history.

## 5. Capabilities on top

Inside a cluster nothing is added: a reference is the name, the facet table is the export table,
a reply slot is a one-shot facet, and spools carry it. This runs with the test vats; **it has not
been run with Res vats**.

Where CapTP as specified does not fit, and why: it assumes a session that ends. Here a connection
is two logs, so it survives restart, a partition is a delay, a promise is in an image and is
replayed, and a fork of a vat forks its half of every conversation (its sends held).

Designed, not built: **pipelining**: a message addressed to `answer (asker, slot)` is sent to the
callee, which forwards it when it resolves the slot; order after shortening is kept by a frame
naming the message it must follow, `after (vat, index)`, held by `link_in`, instead of an embargo
round trip. **Sturdy references**: every reference is one already. **Collection**: no distributed
collector; facets are dropped by revocation and by `GDrop` counts at a boundary; cycles across
vats are kept (as SwingSet and OCapN keep them).

## 6. Moments, forks and branches as things sent

To send a moment: the snapshot at or before it, the journal records after it, and for a cut of
several vats their spool prefixes. The receiver checks `cut_faults`, replays, and holds a branch:
it can open it, ask it, edit it; every send is held; references to vats outside the cut are
severed, exported, or left blank by the sender's choice (G3.md section 4). It cannot enact it as
the original: the original's vat ids belong to the original's writer. **Designed; the restore of
a received cut is not written**, and must use `meta`'s naming of forked vats (not yet agreed:
my question on the bus is unanswered).

## 7. The three rings

| | One machine | A cluster | Another person's machine |
|---|---|---|---|
| Authentication | the directory | one key file; 16-byte keyed BLAKE3 tag per frame (device) | a key per peer; a gate per peer |
| A remote party learns | | every log, whole | only its boundary log; never a vat id, facet or journal |
| Encrypted | | nothing (unbuilt) | must be; unbuilt |
| A bad peer can | | anything: no dishonest machine is tolerated | flood, stall, lie about its own log, fork it (detected by any two holders); not address what it was not given |
| Names | references | references | indices of a table kept per peer (`nsGate`) |

`nsGate`: exports, and three-party handoff without signatures or bearer secrets: the gifter asks
the exporter to hold index i of its own table for a named recipient as gift (gifter, n); the
recipient addresses (gifter, n) in its own table; early arrivals wait. **The functions run in
tests; no gate resident translates Res values, and no two clusters have been joined.**

## 8. The log device (port 10)

Every command begins `req u32`; the answer is an event `10, op, req, status, ...`.
1 STAT `kind, enc_vid` -> `local u8, enc_num count`. 2 READ `kind, enc_vid, enc_num index` ->
the record (status 3: none). 3 APPEND `kind, enc_vid, enc_num index, bytes` -> 0 appended and
durable, 1 same, 2 differs, 3 gap, 4 host failed, 6 not a replica. 4 LIST -> `kind, local,
enc_vid, enc_num count` repeated. A record read is synced first. Contract: a replica is a prefix
of the sequence its caller hands over, and an acknowledged record survives any stop
(`logdev_faults`: kills, loss of power, full disk; tooth: a lying sync). design/MACHINE.md does
not have this section yet.

## 9. Theorems (`netstore/hol/nsProofScript.sml`: unbuilt text, see section 10)

- `replicated_refines`, `replicated_vatSys`: machines with prefix replicas, where a vat receives
  only what its machine holds, have only runs of `cstep`, hence of `vatSys`. Known in substance
  (log shipping); immediate, because it restricts `cstep`. The content is the invariant.
- `copies_at_rest`: when no replica can take a record, replicas equal originals. Known.
- `appends_next_to_replica`: `ns_step` appends only the next record, only to replicas. Stated.
- `cut_ok_consistent`: a cut with no fault is consistent, bytes included. Stated.
- `chain_inj`: a head names its records, absent collisions. Known; stated.
- `snapshot_replay`, `snapshot_then_tail`: instances of `mrun_rest`, `mrun_trans`. Proved before.
- `gate_delivers_granted`, `gate_grants_by_gift`, `send_grants_what_was_sent`: a peer reaches only
  what was exported to it or given by a peer that held it.
- Not stated in HOL: nothing forged is accepted (the device's contract, section 10 of MACHINE.md,
  with `appends_next_to_replica`); convergence under a fair wire.

## 10. What runs, what is built, what is untested

**Runs.** `make -C netstore check`: SHA-256 vectors; segments; cuts with six kinds of fault; three
replicators over a wire that loses, repeats and reorders, two of them never hearing each other,
processes restarted (10 seeds); teeth: two writers, a wire that changes bytes; the gate and
handoff with five attacks. `make -C netstore two`: two machine directories, real processes, real
UDP through `g3wire`: 120 hops, each crossing; kill -9 of all four processes (35 kills); three
partitions; 3062 forged frames refused; replicas byte-identical; a machine that was away; a
damaged replica repaired; tooth: without the key a log is frozen as forked.
**Built on hbox** (HOL4 a9846ebe): nsHash, nsLog, nsSync, nsGate: the definitions that run are
total and typed. **nsProof does not build**: the one attempt stopped at its first proof
(`chain_append`), so no statement in section 9 has been checked by HOL, including the ones with
proof scripts.
**Untested or absent**: two hosts; records near 16 MiB (lists of characters); the truncation
rules; reading segments back in the running program; snapshots; Res vats across machines; the
launcher's placement of vats (the test starts processes by hand); encryption; the replicator as a
resident that can be opened from inside the image.

**Hardest open point.** A vat that loses a journal suffix its peers hold, and runs before
recovering it, forks itself; and a moment sent to another machine needs names for the forked
vats that both sides derive the same way. Both are the same question: what identifies a branch.
