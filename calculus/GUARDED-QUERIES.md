# Reopen a guarded observation at a changed cut

A screenshot can save which permitted observation its program chose. Suppose a vat can initially observe only `true` at address 7. Its screenshot carries two proofs. The first exhibits the particular read it chose. The second handles every permitted read. When the vat gains permission to observe `false` as well, the first proof still supplies its original choice. The second owes a new case, even when the case body is as simple as reflexivity. Recomputing the whole query could silently switch which existential observation the saved run chose.

## Run the example

The file below declares a key and a dependent ticket. The environment gives them the values 10 and 4. Port 0 must supply the lexical grant for that pair. A separate observation table authorizes each allowed outcome of method 7 on that paid pair at the current port. Use the repository’s Cubical Agda executable and Cubical library configuration, or supply `--agda` and `--cubical-dir` as on the generative frame compiler. [Example source](examples/guarded-fiber-query.json)

```sh
s=calculus/examples/guarded-fiber-query.json
q() { python3 -m calculus.guarded_query "$@"; }
q prove "$s" --fact 0 10 4 --read 0 7 10 4 1 -o old.json
q reopen "$s" old.json --fact 0 10 4 --read 0 7 10 4 1 --read 0 7 10 4 0
printf '[1]\n' > equality.json
q repair "$s" old.json equality.json --fact 0 10 4 --read 0 7 10 4 1 --read 0 7 10 4 0 -o resumed.json
q reopen "$s" resumed.json --fact 0 10 4 --read 0 7 10 4 1 --read 0 7 10 4 0
```

| Operation | Answer |
| --- | --- |
| Prove at the old cut | `proved` with certificate `[2,4,0,7,1]` |
| Reopen at the larger cut | `blocked` at `["right"]` with `missing-case-0` |
| Supply reflexivity for the new branch | `repaired` with certificate `[2,4,0,8,1,1]` |
| Reopen the repaired archive | `reopened` |

The old prefix `[2,4,0]` says that the left conjunct chose the true observation and its body returned unit. Repair retains that prefix byte for byte. Proving from scratch at the larger cut picks the first enumerated witness and produces `[2,3,0,8,1,1]` instead. If only false remains permitted, opening the original archive stops at the left conjunct with `unavailable-1`. Removing the lexical grant returns `unpaid-source` before the query can inspect any observation row. [Kernel receiver](../attic/cubical/GenerativeGuardedQueryService.agda)

An external vat can supply the branch certificate as a standalone word array. The receiver reads its own current grants, descends through the original certificate to the reported hole, and checks the supplied piece against the body with the actual observed value bound. For example, replacing `[1]` with the unit certificate `[0]` above returns `rejected-replacement` at `["right","case-0"]` with `wrong-shape`. It leaves the output file intact. If another branch is still missing after a successful insertion, `partial` returns the updated certificate and its next obligation. Use that certificate for the next repair. A partial repair exits with status 1 and saves its checked progress when an output path is supplied. The final repair exits with status 0. [Branch contexts](../attic/cubical/GenerativeGuardedPatch.agda) · [Proof of current-cut authorization for the supplied piece](../attic/cubical/GenerativeGuardedPatchCheck.agda)

Every one-branch repair is an extension in a composable order on certificates. At any historical cut that accepted the input, opening any such extension yields the very same semantic witness. This includes captured existential choices underneath universal functions and applies after any number of repairs. At a cut where the focused observation was inactive, the stronger equality also preserves an existing refusal and its diagnostic. [Preservation of all accepted histories](../attic/cubical/GenerativeGuardedCertificateRefinement.agda) · [Unchanged replay at inactive observations](../attic/cubical/GenerativeGuardedPatchHistory.agda)

## What the program can ask

A guarded family is written over the surrounding generated source telescope and an ordered list of observations already made. A paid subject contains both the key expression and its ticket expression. Each is checked against the receiving declarations. An observation grants access to its result at that point in the computation. Later clauses can mention earlier observations by de Bruijn index. [Family and scope grammar](../attic/cubical/GenerativeGuardedFamily.agda) · [Cold source admission](../attic/cubical/GenerativeGuardedFamilyWireSubject.agda)

| Finite source | Proof returned |
| --- | --- |
| `"one"` | Unit |
| `["same", i, j]` | An equality of the indexed observations or Boolean constants |
| `["both", f, g]` | A proof of each family |
| `["ask", m, [key,ticket], f]` | An actual method grant together with a proof of `f` at its observed result |
| `["each", m, [key,ticket], f]` | A function from each current method grant to a proof of `f` at its observed result |

Use `["seen",0]` for the most recent observation. The executable profile uses natural addresses and Boolean observation results. The metatheory permits sorted methods, higher result types, proof-valued grants and paths between observations. In the circle model an authorized family inspects the deposited warrant itself. Its inhabitation at a cut is equivalent to a current method permission paired with a path from the base point to the phase of that warrant. Different windings survive. The Boolean evaluator decides its own finite profile using a covering proof for its grant table. [Phase separation](../attic/cubical/GenerativeGuardedPhase.agda) · [Constructive finite evaluator](../attic/cubical/GenerativeGuardedFamilyFinite.agda)

The finite certificate records existential choices and a partial table of universal branches. Reopening a certificate emitted at the same cut recovers the original semantic proof. The growth theorem identifies missing universal arms and the revocation theorem tracks a lost existential grant even when another grant exists. The word codec proves both parse-after-write and exact re-emission of every accepted word sequence. This command evaluates the checked Cubical definition. The CakeML request worker is a separate consumer for ordinary admitted request frames. [Certificate interpretation](../attic/cubical/GenerativeGuardedCertificate.agda) · [Exact word codec](../attic/cubical/GenerativeGuardedCertificateWords.agda) · [Request worker](GENERATIVE-FRAMES.md)
