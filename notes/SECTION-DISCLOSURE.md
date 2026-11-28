# Giving a screenshot a public roster

A shared diagram can show “ready” and offer a local detail link while withholding the inspectors, their receipt numbers and the route by which either inspection arrived. The receiver gives the diagram its own names. The same local name can continue to work on a different vat backed by a different authorized inspection.

## Issue a view

The trusted receiving vat first publishes a paid clock section. It may construct that section from an aligned, imported asset while the original vat is offline. Its owner then mounts a disclosure under a fresh local root. Here `paid_token` is a private, full receipt selector from an admitted row. The following request is an **installation command for the custodian**. The public UI receives only the new root. [Transfer and alignment](../runtime/clock_section_transfer.py) · [Installation](../runtime/section_view.py)

```python
command = {
    "op": "publish-section-view", "root": 730, "section": 720,
    "roster": [
        {"name": 40, "point": 2, "reading": True,
         "origin": {"token": paid_token, "as": 80},
         "path": [{"token": paid_token, "offset": 1, "index": 7, "as": 300}]},
        {"name": 41, "point": 2, "reading": False},
    ],
}
binding = {"query": "reading", "section_view": {"world": receiver, "root": 730, "method": "reading"}}
```

The two names may address the same class. Each name has three independent permissions. A value grant reveals which Boolean signs occur in the selected class. A handle grant reveals a local label if the specified token belongs to that class. A path grant reveals a local label at a chosen public index if its named token belongs to that class and its requested private offset exists. A path can use a different token from the handle, and a view may grant a path with neither a reading nor a handle. Local label zero is a valid answer.

| Subscriber operation | Observable result |
|---|---|
| `slot(i)` and `member(name)` | Enumerate names in the receiver's published order, or check membership. The roster length is public. |
| `reading(name)` | 0 for unavailable, 1 for a selected, granted class with no payment, 2 for false alone, 3 for true alone, 4 for conflict. Any positive number of distinct receipts of one sign yields the same reading. |
| `origin(name)` | An optional local handle. A missing token, an ungranted handle, a withheld class and an unknown name all answer `(false,0)`. |
| `step(name,index)` | An optional local hop label. Ungranted and out-of-range private offsets produce the same absent answer. Public indices can be sparse. |

`root-info(730)` returns the format, issuer world and public root. Public primitive citations contain only that public pin, a format tag and the method code. Comparing complete proof archives therefore holds their issuer world and view root fixed. Across different public pins, identical displayed values can still carry different citations. The private source address, token selectors, owner ticket and original clock coordinates stay in the custodian's SQLite binding. The current owner is checked on reached reads and again under the write transaction at regraft. A completed historical query seal still records the answer it actually received.

## What an adaptive client can learn

For a common installed method set, compare two mounted public tables. Their ordered rosters matter to a client allowed to enumerate slots. If a client can check membership alone, reordering is unobservable. For every enabled query, the public reading, handle and sparse path answers must agree wherever that method can address them. Agreement on *each enabled primitive reply* is necessary and sufficient for agreement on *every finite adaptive section dialogue*. If two views differ, the finite comparison can return a single allowed question that separates them. Its choices are public names and indices.

The private interpretation also has an exact criterion for a fixed grant form with unique public names and path indices. The visible tests are agreement on revealed signs, on the presence of the specifically authorized origin token, and on existence of the specifically authorized offsets. The two custodians may instead use **different** private grant forms and still release the same public table. Compare those tables extensionally. Two equal public results can have different historical origins by design. [Installed methods and adaptive clients](../hol/sectionDisclosureInterfaceScript.sml) · [Private grant semantics](../hol/sectionDisclosureGrantScript.sml) · [Constructive separating query](../attic/hol/sectionDisclosureProbeScript.sml) · [Public packet theorem](../hol/sectionViewWireScript.sml)

The same translated CakeML closure computes the release and answers the subscriber. Its private installation packet carries one selected source class, receipt identifiers and lengths, plus one receiver rule. Its public query packet carries only the projected rows. HOL proves the installer emits exactly the authorized row, that the row is acceptable input to the public mux, and that any failure of the private tests for a fixed form yields a permitted question with distinct returned word sequences. The host supplies trusted paid-section records, binds private coordinates, enforces the current owner and transactions, and stores the private dictionary. The fully addressed contents of an itinerary are unnecessary for the private worker's offset-existence check. [Private source capture](../attic/hol/sectionViewInstallCaptureScript.sml) · [Translated service](../cake/sectionViewServiceScript.sml) · [Native equivalence and separator](../attic/cake/sectionDisclosureNativeSecurityScript.sml)

The UI's `visit` opens a receiver-provided `details(handle)` application method. A saved interaction can wait at that public call. `act` asks the application's separate decision method and can feed a guarded write. The application owns admission at those methods. A guessable public handle identifies a detail; the detail provider must enforce its own disclosure policy. Comparisons through arbitrary app callbacks need those callbacks to make equivalent public replies and effects after equivalent interaction histories. Private database access, transport timing, worker resource consumption and privileged administrative operations are outside the published observation interface. [Authored client](../calculus/section_view_client.py) · [Write at the current cut](../runtime/query_regraft.py)

Run `python3 examples/section_view.py` with the Candle backend configured. It opens two copies of one issued vat identity. One holds an inspection from root 602, the other also holds an inspection from 607 and selects that other inspection via a longer itinerary. All 21 public queries produce identical sealed derivations, including their consumed reads, statement and proof. A writer receives 52. After the receiving owner changes, a second staged writer that consumed the view is refused. A third writer with the same methods installed can still commit because its query called only the separately granted application action. [Two paid histories, one public interface](../examples/section_view.py)

In `python3 examples/section_view_handoff.py`, MID saves a running visit just as it calls `details(80)`. PORT rehydrates that same visit twice after the donor has gone offline. Its reading-only view displays 3 and the visit finds no details. Its stronger view exposes a different inspection handle, so the resumed client calls `details(95)`. The returned value is 29. A separate action writes 52 under PORT's own authority. A second staged action loses its receiving owner grant and leaves its target untouched. The public query archive travels separately from the trusted custodian's paid section. [Offline handoff and guarded writes](../examples/section_view_handoff.py) · [Installer output as the next native read input](../attic/cake/sectionViewHandoffExecutionScript.sml)

## Let a subscriber give another viewer a narrower view

Suppose the current view names a hatch inspection 40 and exposes its public handle 80. A participant can give a second viewer the name 5, retain that inspection's reading, and issue a new handle of its own. The participant can also map one selected itinerary step. This program opens the new step only if the old view answers exactly 300 at public index 7. Both the new handle 0 and the new hop 0 are legitimate labels.

```python
child = {
    "op": "derive-section-view", "root": 731, "parent": 730,
    "program": [{"name": 5, "from": 40, "reading": True,
                 "origin": {"expect": 80, "as": 0},
                 "path": [{"index": 2, "from": 7, "expect": 300, "as": 0}]}],
    "methods": ["slot", "member", "reading", "origin", "step"],
}
```

The installed parent controls which questions the program may ask. It confirms each source name through membership when that method is available. A parent offering only roster enumeration can confirm the requested names by scanning slots until the last required name appears. Failure to find a name consumes the terminal empty slot. A program requesting an unheld field method fails before any queries. A permitted comparison whose expected label differs leaves the child field absent. Each issued name and each path index within a name must be unique. Several issued names can start from the same parent row. [Grant language and acquired parent questions](../hol/sectionAttenuationScript.sml) · [Parent occurrence for every released handle](../attic/hol/sectionAttenuationGrantsScript.sml)

An entire row list can depend on what the subscriber sees. Supply `program` as `{"resident": operation_source, "inputs": arguments, "alternatives": [rules0, rules1, ...]}`. An ordinary operation program receives typed, lexically scoped methods of the parent and returns the zero-based ordinal of its selected alternative. Its scalar expressions run on the existing CakeML expression machine. A reached method must be held and a returned ordinal must name a declared alternative. For example, the same source can publish a reading alone on a positive inspection and publish a local link on conflict. The stored derivation records the parent questions actually asked by the selector and the selected rule's acquisition trace. [Resident selector](../runtime/section_attenuation_source.py) · [Installation of the chosen program](../runtime/section_attenuation.py)

Two parents whose authorized answers agree on the actual acquisition trace produce the same complete worker reply, including refusals. A grandchild can use different names, a different published order and a different method ceiling. If a finite chain of derived interfaces lets an adaptive viewer distinguish the original two parents, some allowed question actually asked of the original parent distinguishes them. Fusion into one projection preserves a refusal only if it also checks the discarded intermediate declarations. A first stage asking for a missing name must still fail even if the second stage would discard that name. [Acquisition and wire result](../hol/sectionAttenuationWireScript.sml) · [Finite chains and separating observations](../hol/sectionAttenuationAuthorityScript.sml) · [Composition with the full admission check](../hol/sectionAttenuationComposeScript.sml)

A selector can itself disclose a parent fact. Two alternatives can each produce the same table at both parent cuts, yet choosing the empty roster when a read is false and a one-name roster when it is true exposes that bit. HOL tracks every reached selector question along with the chosen program's acquisition. The depth of the authored operation bounds its number of lexical requests. Agreement on the union of those reached, answered questions suffices for the same choice and the same child result. [Selector control and wire result](../attic/hol/sectionAttenuationSelectorWireScript.sml) · [Source semantics and depth bound](../attic/hol/sectionAttenuationSelectorSourceScript.sml)

The shipped section worker now accepts all three operations. Mode 2 projects an authorized private source row, mode 1 answers a public question, and mode 3 derives a new named interface from public parent rows and returns its acquisition tape. The HOL4/CakeML translator proves the successful and refused mode-3 answers for arbitrary well-formed inputs and preserves the earlier service's answers for every other opcode. The full Python operation compiler, host permission checks, SQLite commit ordering and network routing retain their own implementation boundaries. [Worker entry and closure theorems](../cake/sectionAttenuationServiceScript.sml) · [Executable input and result codecs](../hol/sectionAttenuationWireScript.sml)

### Custody of the new interface

An issuer may give a view an explicit `portable: true` grant at publication. Each derived view must separately request onward export and hold both roster methods. This permission discloses a complete ordered roster and the full finite list of released sparse path indices for an enabled step method. Point queries alone cannot enumerate an unknown sparse support with a finite stopping rule. Other fields are included only when their methods are held. Descendants can copy or rename authorized public proof handles. The original payment, actual route and private selector stay with their custodian. [Transfer format and canonicalization](../runtime/section_interface.py)

`mesh.copy_section_interface(world, root, target, as_root, sponsor)` reads the advertised export at the addressed source. The receiving vat checks the carrier and installs it under the intersection of the transmitted grant and its own current sponsor's methods. A later restart needs only that local store. A change to the sponsor invalidates further reads and writes tied to the old ticket. Revocation at a disconnected donor is invisible to this independently sponsored receiver. The digest identifies the released bytes. The operator supplies trust in the addressed vat, the local SQLite store and its command routing. An application must grant and validate its own open callbacks and writes at the receiving cut. [Three-vat attenuation and denied onward grants](../tests/test_section_interface.py)

For a common issuing pin and grant, two fully enumerable portable tables have equal canonical export images exactly when every enabled public inquiry agrees. This compares all possible replies. It gives no terminating procedure to enumerate unknown sparse indices from a point interface. Any reader that stops after checking finitely many indices on an empty map gives the same transcript on a map with one entry at a fresh index. The latter map requires different export bytes. Distinct image hashes can consequently be legitimate privileged observations. A chain of receiving sponsors intersects the grants at each hop. A final recipient can accept an empty interface. [Canonical image equality](../attic/hol/sectionInterfaceReleaseScript.sml) · [Sparse enumeration obstruction](../attic/hol/sectionInterfaceEnumerationScript.sml) · [Exact grant intersection over a chain](../attic/hol/sectionInterfaceSponsorshipScript.sml)

### Reissue the subscriber's program against another parent

The author of a derived local view can request `reissuable: true`. This separately authorizes executing its private source on a new local parent. It can expose the effect of branches that the earlier cut never reached. A viewer receiving a portable table can author a new program over the released interface. That table contains no copy of the previous author's private source or local reissue grant.

```python
mesh.invoke(receiver, {"op": "derive-section-view", "root": 733,
                       "parent": 732, "previous": 731})
```

With the same available parent methods, the receiver checks the old selector and projection answers against the new parent in order. If they agree, it installs the previously proved rows at the new root. If an answer changes, it stops checking the old tape and executes the saved source at the new cut. If the roster method ceiling changes, it begins with fresh execution because even the way membership is checked may change. The receiving author grants and the parent grants must cover what this run reaches. The private journal records both alternative ordinals, the first changed observation and which public questions the new run added or dropped. Both the issuing owner's ticket and the receiving owner's ticket must still be current when SQLite commits the new root. The issued view thereafter belongs to its named receiver. [Checked current-parent transport](../attic/hol/sectionAttenuationSelectorWireScript.sml) · [Reissue and currentness](../runtime/section_attenuation.py)

`python3 examples/section_view_regraft.py` exercises three changes with MID offline. Adding a second positive inspection changes the paid proof inventory while preserving every answer PORT's subscriber used. PORT reuses the earlier rows. When the new inspection contradicts the first one, `reading(40)` changes from 3 to 4. The running source now asks for `step(58,7)`. Two conflicting parents agree on every question in the old footprint. One releases step label 300 and the other withholds it. The former issues child name 9 with a newly relabelled hop 99. The latter issues child name 5. HOL proves that every decoder confined to the refreshed historical answers must give an incorrect prediction on at least one of those two cuts. The original view and its public query seal remain available in their original form. [Running subscriber and two distinct continuations](../examples/section_view_regraft.py) · [Checked obstruction for the authored selector and its child query](../attic/hol/sectionAttenuationRecutObstructionScript.sml)
