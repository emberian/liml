# Reopening a program over a changed environment

A resident asks for a shipment’s item number. The western depot answers from its manifest. After a handoff, the eastern depot justifies the same item number from another manifest. A pricing client can retain its running continuation. A reviewer can ask to see the new judgment’s premises and withhold its approval. Both clients run in the same source language and share the shipment computation.

```sh
python3 examples/environment_queries.py
python3 examples/query_citations.py
python3 examples/query_vat_handoff.py
python3 examples/query_candle_leaf.py
```

In the first example, the original desk shows `(42, true)`. Its source reads depot 10 and its permit for statement 301. The receiver chooses a different publication. It reads depot 20, the new manifest, the same price for item 7, and the permit for statement 302. Its cut initially withholds that last read. The archived continuation parks at `desk(1) → audit(1) → permit(302)`. Both of the pricing client’s previous reply continuations survive. The audit client must follow its new reply. Once the receiver supplies the new permit, cold opening the parked graph and renewing its leaves yields the same graph as a fresh run, with display `(42, false)`. The originating vat is offline throughout. [Executable desk](examples/environment_queries.py)

## What the image contains

An environment names primitive read signatures and ordered definitions. An ordinary definition is a unary lexical `OperationProgram` over previously declared reads. It can compute arguments from earlier replies, branch on results, and return nested pairs. Two visits to the same query and typed argument at one snapshot share one derivation. Each primitive read has a typed value or is unavailable. A witnessed negative answer, such as the Boolean `false`, is a completed observation. A withheld leaf parks the entire enclosing chain. [Typed source and incremental evaluation](runtime/environment_queries.py)

An archive carries the source and its reachable derivation graph. Each node names its argument, ordered calls, and outcome. Child references point to preceding nodes. A receiver selects its admitted source, opens the archive, and reconstructs every local continuation against the packaged CakeML evaluator. This establishes what the archived primitive statements imply. Reacquiring the computation then consults the receiver’s own primitive cut, in demand order. A changed reply starts the source continuation at the first difference. The evaluator never polls the abandoned tail. Previously reached subqueries can still be shared if the new branch asks for them. A later repair starts from precisely the dependencies reached by this run. [Receiver-selected immutable vat roots](runtime/environment_cut.py)

The durable vat entry points execute this same evaluator inside its owning process. `start-environment-query` selects a branch, source, root query and argument, and its own list of admitted local table roots. An optional foreign archive supplies conditional derivations. `renew-environment-query` requires the current ticket and a fresh choice of roots. `seal-environment-query` publishes a captured image at an immutable root. In the handoff example, vat 17 closes before vat 29 starts. Vat 29 rechecks the image, records a wait in SQLite, restarts, and resolves the new proof against its own publications. Withdrawing the new approval parks the branch again. A stale preceding turn cannot restore it. [Physical vat handoff](examples/query_vat_handoff.py) · [Durable storage and tickets](runtime/environment_store.py)

## Referring to the evidence from inside source

Two unary declarations illustrate the distinction. A resident may call either declaration and pass the returned reference as an ordinary natural argument to another service.

```json
["what", {"cite": "item", "observe": "statement"}]
```

```json
["why", {"cite": "item", "observe": "proof"}]
```

Both return a pair containing the typed item value. The second field of `what` names the judgment with its installed source, query, argument, result type, and result. The second field of `why` names the derivation of that judgment, including its ordered premise references and any public origin words supplied at a primitive. `image.resolve(reference)` opens the corresponding record. Repeated references can be followed through the graph. At a new cut the reviewer asks about the particular new derivation of `item(1) = 7`, while retaining its previous continuation for the statement. The old approval cannot answer the request for the new derivation. [Source-level proof-sensitive reviewer](examples/query_citations.py)

References use SHA-256 over canonical, domain-tagged records. Genuine issuance comes from the receiving computation. Reopening the source and renewing its selected leaf publications establishes what it can reference at its current cut. Each evaluation rejects different observed preimages that acquire one identifier, including a conflict between its admitted old and current derivations. An isolated identifier grants no read or write. An archive contains its reached primitive values and public origins. Sharing that archive discloses those observations to its recipient.

HOL4 characterizes exactly what can be opened through such a reference. Once both finite collections pass the shared collision check, equal registered statements have equal tagged payloads. Two registered proof roots compare equal exactly when their complete finite unfoldings agree on the statement, origin and ordered list of premise proofs at each vertex. The DAGs can share subderivations differently and use different vertex indices. Repetition and order of premises remain observable. This argument needs injectivity only on the admitted records, which the local collision check establishes. [Registration and cutoff](hol/derivedQueryCitationScript.sml) · [DAG identity](hol/derivedQueryDagScript.sml)

## Grounding a primitive in a Candle theorem

A receiving vat can interpret a named natural-valued primitive at one argument as a common witness for a selected finite family. Its cut names the exact expected scope and case table and an immutable local proof root. When the program demands the leaf, the vat independently replays the offered certificate with Candle and places the exported theorem's digest in the primitive's query proof. Two clients asking for the statement and the proof of that leaf share one replay at the cut. Withdrawing the pin parks the callers, even if the branch still contains the successful old image. [Witness admission](runtime/environment_witness.py)

The executable starts with witness 7 for case 41. The receiving fiber adds case 53, with alternatives in a different order. A transport proof combines the carried row with a proof for the new row. The receiving vat opens the same query statement and a different query proof. It rejects both the original one-row theorem offered against the enlarged scope and a substituted theorem identifier. The named primitive's application-level meaning comes from the receiver selecting this interpretation. Candle checks membership in its supplied finite table. Completeness of a database extraction would require further evidence from that database. [Two-vat Candle handoff](examples/query_candle_leaf.py) · [Closed Candle proof transport](candle/transport.py)

## What a change preserves

HOL4’s `dq_plan_longest` identifies the longest old reply prefix supported at a new cut. Its stored successor control resumes exactly there. `dq_repair_fresh` proves reconstruction agrees with fresh bounded execution. For a query over derived reads, `dq_outer_local` needs admitted supplier tapes only for the requests the archived caller reached. `dq_first_public_change` gives the first altered public answer and resulting control. A supplier can expose its result or an observation of its complete tape. `dq_renew_exact` and `dq_renew_repeat` characterize the entire new checkpoint list across repeated changes. [Adaptive repair](hol/derivedQueryRepairScript.sml) · [Renewal and changed support](hol/derivedQueryRenewalScript.sml)

For the admitted lexical fragment, the query key includes the operation’s argument and result types. The saved control contains the pending argument, lexical cells, and residual source. `dqe_reopen` relates replay of the original method on its new replies to the incremental control reached using the shipped CakeML scalar interpreter. `dqe_renew` identifies its renewed checkpoints with the fresh source trace. The refinement uses the same empty nested receipt segment that the interpreter supplies for a plain typed query answer. [Lexical control](hol/derivedQueryLexicalScript.sml) · [CakeML refinement](cake/derivedQueryExecutionScript.sml)

For a dependent reply, equality of the public values can carry information about how the cuts were identified. Given **one chosen path** of public replies, Cubical Agda proves that retaining a particular continuation, chosen play and warrant through that path suffices to transport every downstream predicate. Requiring transport of *every* downstream type entails such a path of packages. For truth-valued observations, its mere existence suffices. Two cut changes compose, including a subsequent program bound to the retained play. One source example exchanges one private supplier read for two. Another preserves the public answer while changing the outcome of an evidence-reading client. A clock swap requires a different port witness. [Dependent cutoff and bind](cubical/DerivedQueryCutoff.agda)

The host realizes the finite acyclic, value-observing fragment and explicit statement/proof citations. The local CakeML worker evaluates lexical expressions. The Python host validates the DAG, links names, dispatches reads and holds immutable cursors. Applications provide pure reads at one receiving snapshot. The included vat adapter pins each admitted read to a singleton publication and a method. General higher paths, correlation among primitive observations, disclosure policies for entire archives, and distributed agreement on a live changing snapshot each need additional structure.

## Relation to Breadstuffs

Breadstuffs’ `docs/desktop-os-research/REHYDRATABLE-SURFACES.md` places the compositor over a witness graph and asks a membrane to negotiate reacquisition per viewer. In `Dregg2/Deos/Rerender.lean`, `rerender_square` commutes a content update with the viewer projection when the affordance gates survive the edit. `Reactive.lean` makes actual firing depend on a transition, a time window and the viewer’s authority. `Membrane.lean` proves that repeated sharing only attenuates granted rights. The query image reconstructs a read-side projection even when the *next* primitive demand changes. A successful old derivation remains usable as a historical statement. Actuation at the receiving cut needs its own current authority.

Breadstuffs also has a concrete query implementation. At revision `93f2893d8`, `dregg-query/src/attested.rs` rederives query answers over a certified receipt range, and `windows.rs` checks that paged windows cover a common committed log without omission. That is one possible interpretation of a primitive evidence provider. Here a trusted cluster supplies a closed typed leaf at a pinned table root. Availability of an observation, a certified negative observation, and an actual absence from the authoritative log have different meanings.
