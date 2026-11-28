# Giving a screenshot a public roster

A shared diagram can show “ready” and offer a local detail link while withholding the inspectors, their receipt numbers and the route by which either inspection arrived. The receiver gives the diagram its own names. The same local name can continue to work on a different vat backed by a different authorized inspection.

## Issue a view

The trusted receiving vat first publishes a paid clock section. It may construct that section from an aligned, imported asset while the original vat is offline. Its owner then mounts a disclosure under a fresh local root. Here `paid_token` is a private, full receipt selector from an admitted row. The following request is an **installation command for the custodian**. The public UI receives only the new root. [Transfer and alignment](runtime/clock_section_transfer.py) · [Installation](runtime/section_view.py)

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

The private interpretation also has an exact criterion for a fixed grant form with unique public names and path indices. The visible tests are agreement on revealed signs, on the presence of the specifically authorized origin token, and on existence of the specifically authorized offsets. The two custodians may instead use **different** private grant forms and still release the same public table. Compare those tables extensionally. Two equal public results can have different historical origins by design. [Installed methods and adaptive clients](hol/sectionDisclosureInterfaceScript.sml) · [Private grant semantics](hol/sectionDisclosureGrantScript.sml) · [Constructive separating query](hol/sectionDisclosureProbeScript.sml) · [Public packet theorem](hol/sectionViewWireScript.sml)

The same translated CakeML closure computes the release and answers the subscriber. Its private installation packet carries one selected source class, receipt identifiers and lengths, plus one receiver rule. Its public query packet carries only the projected rows. HOL proves the installer emits exactly the authorized row, that the row is acceptable input to the public mux, and that any failure of the private tests for a fixed form yields a permitted question with distinct returned word sequences. The host supplies trusted paid-section records, binds private coordinates, enforces the current owner and transactions, and stores the private dictionary. The fully addressed contents of an itinerary are unnecessary for the private worker's offset-existence check. [Private source capture](hol/sectionViewInstallCaptureScript.sml) · [Translated service](cake/sectionViewServiceScript.sml) · [Native equivalence and separator](cake/sectionDisclosureNativeSecurityScript.sml)

The UI's `visit` opens a receiver-provided `details(handle)` application method. A saved interaction can wait at that public call. `act` asks the application's separate decision method and can feed a guarded write. The application owns admission at those methods. A guessable public handle identifies a detail; the detail provider must enforce its own disclosure policy. Comparisons through arbitrary app callbacks need those callbacks to make equivalent public replies and effects after equivalent interaction histories. Private database access, transport timing, worker resource consumption and privileged administrative operations are outside the published observation interface. [Authored client](calculus/section_view_client.py) · [Write at the current cut](runtime/query_regraft.py)

Run `python3 examples/section_view.py` with the Candle backend configured. It opens two copies of one issued vat identity. One holds an inspection from root 602, the other also holds an inspection from 607 and selects that other inspection via a longer itinerary. All 21 public queries produce identical sealed derivations, including their consumed reads, statement and proof. A writer receives 52. After the receiving owner changes, a second staged writer that consumed the view is refused. A third writer with the same methods installed can still commit because its query called only the separately granted application action. [Two paid histories, one public interface](examples/section_view.py)
