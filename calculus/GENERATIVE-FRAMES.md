# Compiling a dependent request frame

A frame computes a request key and a warrant for that key. When a reply arrives, its destination and callback run in the original environment extended by the reply. The JSON source format accepts raw, scoped expressions for all four fields. The Agda decoder checks the declarations, checks each operand's dependent type, and normalizes the accepted program to four variable selectors. The native worker checks the supplied grant facts again at issue and delivery.

From the repository root, with Agda and cubical-0.9 available, run the example below. `AGDA` can name the compiler executable and `CUBICAL_DIR` can point at the directory containing `cubical.agda-lib`. Each command writes its successful result to a file suitable for sending to the next vat.

```sh
python3 -m calculus.generative_frame compile calculus/examples/generative-source.json -o image.json
python3 -m calculus.generative_frame issue image.json \
  --fact 0 10 4 --fact 0 20 6 --fact 1 10 5 -o offer.json
python3 -m calculus.generative_frame deliver offer.json --reply 9 \
  --fact 0 10 4 --fact 0 20 6 --fact 1 10 5 --fact 1 10 9 --fact 0 10 8
```

The source declares keys 10 and 20 followed by their respective tickets 4 and 6. Its key expression projects the first component of a dependent pair. Its permit expression applies a constant function to a ticket that must belong to key 10. The clock exchanges the two ports, moving permit 4 to 5. The independently supplied reply 9 moves back to 8. The callback selects the arriving reply. Delivery returns `[3,10,10,9,8,8,3]`, including the original reply, its transported value, the callback output and the clock code. Omitting the current grant `0 10 8` returns `[2]`. [Authored JSON frame](examples/generative-source.json)

To see why a discarded argument matters, change the last `["slot", 1]` in `frame.permit` to `["slot", 0]`. The function still returns the original permit. Its argument now belongs to key 20. Compilation rejects the frame before an offer can be issued.

## Pause inside the key conversion

The example key applies a function to a dependent pair. Its argument passes the key and its warrant together through the identity on their dependent pair type. The outer function projects the key from its bound pair. The cursor saves the original source, the selected occurrence and the kernel's encoding of the intermediate key. The saved term projects from an application that still has to reduce. `--at` takes a path of child indices from the key root. Omitting it selects the root.

```sh
python3 -m calculus.generative_frame park calculus/examples/generative-source.json -o key-cursor.json
python3 -m calculus.generative_frame advance key-cursor.json --at 0 -o next-cursor.json
python3 -m calculus.generative_frame resume next-cursor.json --clock-extension 1 \
  --fact 0 10 4 --fact 0 20 6 -o returned-offer.json
python3 -m calculus.generative_frame debts returned-offer.json --reply 9 \
  --fact 0 10 4 --fact 0 20 6
python3 -m calculus.generative_frame deliver returned-offer.json --reply 9 \
  --fact 0 10 4 --fact 0 20 6 --fact 0 10 9
```

`advance` selects child 0 of the projection and contracts the identity application, leaving the projection of the concrete pair. The v2 archive stores both addressed transitions and both intermediate terms. `resume` checks the original source and every intermediate, then runs the remaining projection. Changing just the first stored intermediate invalidates replay even when the last intermediate is correct. The original one-step cursor can also be resumed directly. It lowers the remaining frame using the archived home and values. The native worker checks the original scope against the caller's current grants before issuing. Omitting the grant for the second key, `(0,20,6)`, prevents issue even though the callback returns at key 10.

The extra swap takes the request back to its starting port. Its two-swap history has code 7. The externally arriving ticket, transported ticket and callback each require the same new fact. `debts` returns `[4,1,0,10,9]` (one missing triple). Supplying that triple allows delivery and produces `[3,10,10,9,9,9,7]`. A fresh native process can inspect or deliver the offer with Agda absent. The saved syntax and the payment of the current cut are separate inputs.

### Fork and join two saved conversions

The fork example projects a dependent pair. Two vats can simplify its key and ticket independently, each from the same source and capture. The occurrence `0 0` is the application's position on the key side. The occurrence `0 1` is the application's position on the ticket side.

```sh
python3 -m calculus.generative_frame park calculus/examples/generative-fork.json --at 0 0 -o left.json
python3 -m calculus.generative_frame park calculus/examples/generative-fork.json --at 0 1 -o right.json
python3 -m calculus.generative_frame advance left.json --at 0 0 -o left-twice.json
python3 -m calculus.generative_frame advance right.json --at 0 1 -o right-twice.json
python3 -m calculus.generative_frame merge left-twice.json right-twice.json --order left-first -o joined.json
python3 -m calculus.generative_frame resume joined.json --fact 0 10 4 -o offer.json
python3 -m calculus.generative_frame deliver offer.json --reply 9 --fact 0 10 4 --fact 0 10 9
```

`merge` reopens the exact authored program and its saved world, replays the longest exact common history, then checks every archived intermediate in both suffixes. Each contraction in one branch must address a subterm disjoint from every contraction in the other. Within either branch a later contraction can depend on an earlier one. Agda reconstructs both schedules to the same annotated term and returns newly computed intermediate words after the opposite branch runs. Each completed cursor retains its own archived prefix verbatim. In this example both orders deliver `[3,10,10,9,9,9,1]`. Use `--order right-first` for the other resumable cursor or `--order both` to inspect both histories in one JSON object. Cross-branch overlap, different origins and stale intermediates fail the join. [Typed commuting square](../attic/cubical/GenerativeConcurrentKeyTrace.agda) · [Arbitrary finite branch merge](../attic/cubical/GenerativeKeyTraceGrid.agda)

The two histories can be distinguished at their first occurrence after the fork. For the pure source conversion, Agda proves that the transported permit agrees in both schedules. If a remote reply comes with the same fresh witness, an arrival proof valid in one schedule can be transported to the other. The reconstructed callbacks then return equal evidence, even when the types of keys, tickets and warrants have higher paths. [Histories, permits and callbacks after a join](../attic/cubical/GenerativeKeyTraceGridMeaning.agda)

### Carry the addresses and reconstruct the intermediates

A long history can store the complete annotated key once per contraction. For transport, the original source and the sequence of root-relative addresses suffice to regenerate those terms. The following commands audit the full `joined.json` from the fork example, archive just the addresses with the original source, and reconstruct an ordinary v2 cursor.

```sh
python3 -m calculus.generative_compact pack joined.json -o addresses.json
python3 -m calculus.generative_compact unpack addresses.json -o restored.json
python3 -m calculus.generative_frame resume restored.json --fact 0 10 4 -o restored-offer.json
```

Packing checks every claimed intermediate before dropping it. Unpacking opens the original source and capture, then contracts each address at the annotated term reached by its prefix. Each reconstructed stop agrees with the corresponding original stop, including every intermediate word. This representation can travel as a proposed source history. A publisher expands mixed or address-only proposals in one pass and submits the full reconstructed preimage to its usual independent checker before issuing a publication root. Callbacks and grants are still admitted at the receiving cut. [Exact reconstruction and mixed claims](../attic/cubical/GenerativeCompactHistory.agda) · [Word-level round trip](../attic/cubical/GenerativeCompactHistoryWire.agda)

### Run a projected copy

The example in `generative-source.json` was written in a scope with tickets 4 for key 10 and 6 for key 20. Its four annotated operands need only key 10 and ticket 4. To save that smaller execution environment, present both original grants at compilation. Keep the resulting image for the next two commands.

```sh
python3 -m calculus.generative_frame compile calculus/examples/generative-source.json \
  --projected-source --fact 0 10 4 --fact 0 20 6 -o projected.json
python3 -m calculus.generative_frame issue projected.json \
  --fact 0 10 4 --fact 1 10 5 -o projected-offer.json
python3 -m calculus.generative_frame deliver projected-offer.json --reply 9 \
  --fact 0 10 4 --fact 1 10 5 --fact 1 10 9 --fact 0 10 8
```

The original grant for key 20 is due when producing the projection. Omitting `--fact 0 20 6` at compilation refuses it. After payment, the image has two lexical rows and carries its original clock. Issue and delivery take their own current facts. Delivery returns `[3,10,10,9,8,8,3]` even if the unused grant has since expired. Comparing the full and projected compilers gives an equality of the actual executable plans, including their behavior on every possible later reply. Restoring the larger scope requires the omitted evidence at the restoration cut. [Projection and initial grant audit](../attic/cubical/GenerativeNativeSliceImage.agda) · [Plan equality and fresh-cut obligations](../attic/cubical/GenerativeNativeSliceCorrect.agda)

Run the same commands with `calculus/examples/generative-projected-capture.json` as the source. Its callback is a free function, supplied by the capture. The receiver checks every argument of the capture, applies the substitution inside the written program, pays the complete receiving cut, then computes the slice. Here the closure returns captured ticket 4 on delivery, giving `[3,10,10,9,8,4,3]`. Changing the unused capture argument at index 0 from `["slot",0]` to `["slot",2]` presents a ticket for the wrong key. The original capture check refuses it even though the callback never mentions that argument and both grants were supplied. Only the final receiving storage needs ground key and ticket slots. [Source and captured function](examples/generative-projected-capture.json) · [Capture audit](../attic/cubical/GenerativeNativeSliceCapture.agda) · [Comparison with the original higher-order computation](../attic/cubical/GenerativeNativeSliceCaptureCorrect.agda)

### Regraft onto a larger telescope

The capture example also leaves its callback as a free function. Its saved cut closes that function over a key and one ticket. The receiving cut extends those declarations with a ticket of value 8 and supplies a checked substitution for every source slot.

```sh
python3 -m calculus.generative_frame park calculus/examples/generative-capture.json -o open-cursor.json
python3 -m calculus.generative_frame resume open-cursor.json \
  --regraft calculus/examples/generative-grown-cut.json --clock-extension 1 \
  --fact 0 10 4 --fact 0 10 8 --fact 1 10 5 -o grown-offer.json
python3 -m calculus.generative_frame debts grown-offer.json --reply 9 \
  --fact 0 10 4 --fact 0 10 8 --fact 1 10 5
```

Issue requires the retained ticket 4, the newly declared ticket 8 and the transported outgoing warrant 5. For a remote reply 9, the clock brings back 8. Its local fact is already present. The native debt report is `[4,1,1,10,9]`; adding the remote fact `--fact 1 10 9` allows `deliver` to return `[3,10,10,9,8,8,3]`.

The target supplies its `spine`, `declarations`, `arguments` and `values`. The capture and replacement substitutions must type-check. The example retains the old values as a prefix, so the prior local grant remains due. A different well-typed substitution can realize an open callback differently. In a copy of the target JSON, set `arguments[0][2]` (the callback body) to `["slot",2]`. This selects the older ticket captured under the lambda. Resume the same cursor with those target arguments and the same facts. Delivering the same remote reply now yields `[3,10,10,9,8,4,3]`. The remote ticket and its transport agree in both runs; the observable callback result changes.

### Quote several possible replies

At the grown cut, compare possible remote tickets 9 and 10 in one call. A repeated candidate keeps a single copy of every missing fact.

```sh
python3 -m calculus.generative_frame quote-roster grown-offer.json --replies 9 9 10 \
  --fact 0 10 4 --fact 0 10 8 --fact 1 10 5
```

A successful report starts with `[5,count]`, followed by five words per missing fact. Each row gives the port, key, ticket, a candidate reply that needs the fact, and the reason. Reason 0 identifies a lexical ticket, 1 the transported issue warrant, 2 a remote arriving reply and 3 its transport home. Here ticket 9 needs its remote grant. Ticket 10 needs its remote grant and the grant for ticket 11 back at home. Supplying all three allows either candidate to resume from the same saved offer. An empty candidate list yields `[5,0]` after the worker checks the offer. [Proofs and scope of the executable model](GENERATIVE-SEMANTICS.md)

## Read a reply before deciding whether to ask again

The branch program takes an ordinary reply, reads its warrant through an installed method, then either returns or issues a second ordinary request. Both branches reach physical cut 0. Their remaining interactions differ.

```sh
python3 -m calculus.generative_branch export cubical/GenerativeBranchWordImage.agda authored -o branch.json
python3 -m calculus.generative_branch open branch.json calculus/examples/generative-branch-cut.json -o ask.json
python3 -m calculus.generative_branch reply ask.json 1 -o read-true.json
python3 -m calculus.generative_branch read read-true.json --grant 0 0 1
```

The last command returns `[8,0,1,0,0]`. Fork from the same ordinary request and supply a different independent reply:

```sh
python3 -m calculus.generative_branch reply ask.json 0 -o read-false.json
python3 -m calculus.generative_branch read read-false.json --grant 0 0 0 -o second-ask.json
python3 -m calculus.generative_branch history-debts second-ask.json --grant 0 0 1
python3 -m calculus.generative_branch reply second-ask.json 1 --grant 0 0 0
```

The debt quote `[9,1,0,0,0]` asks for the one missing grant `(physical 0, key 0, warrant 0)`. This was the read that selected the branch. After paying it, the independent second reply yields `[8,0,0,0,1]`. Supplying only `--grant 0 0 1` on that same reply returns `[2]`; the earlier read has lost its authority. The `read` command supplies unit and consults the current grants. The method computes its branch using the previously delivered warrant.

An ordinary offer begins with tag 6, a method-read offer with 7, and a terminal result with 8. The next four words give the physical cut, logical key, raw unit token (0) and warrant. A pending offer also contains the original cut, declarations, completed events and source. Subsequent commands can use just the offer and current grants on a machine with the native worker. `history-debts` covers completed reads; a newly pending read is charged when consumed. The quoted facts also allow the CLI to rederive the saved status header before displaying the quote. [Checked source archive](../attic/cubical/GenerativeBranchWordImage.agda) · [Native replay and transfer](../attic/cake/generativeDemandExecutionScript.sml)

### Compare and cull future computations

`ask.json` and `second-ask.json` from the preceding example display the same pending request, `[6,0,0,0,0]`. A second invocation of the same ordinary reply reveals different continuations.

```sh
python3 -m calculus.generative_branch compare ask.json second-ask.json --fact 0 0 0 --fact 0 0 1
python3 -m calculus.generative_branch cull ask.json second-ask.json ask.json --fact 0 0 0 --fact 0 0 1
```

`compare` returns either `{"equivalent":true}` or a concrete installation, event suffix and the resulting left and right displays. At the installation above the witness is the single ordinary event `[0,0,0]`. Replay it on each offer with `reply OFFER 0 --grant 0 0 0 --grant 0 0 1`. The earlier offer requests a method read (`[7,0,0,0,0]`) and the later one returns (`[8,0,0,0,0]`). A witness can be empty when the two images already reopen differently. The suffix is shortest at the reported installation.

`cull` returns original zero-based indices of representatives and one representative index per input, preserving the user's input order in that mapping. This run keeps indices `[1,2]` and maps the three inputs to `[2,1,2]`. The duplicate first offer shares a representative with its copy. The later offer retains its own representative despite its identical current display. Culling only produces a selection; all input files remain available.

With no `--fact`, comparison uses an empty installation. `--all-cuts` instead quantifies over all fixed installations and every future event suffix in this branch language. Two completed histories can coalesce at an empty cut because both historical reads have lost permission, yet separate when one read is authorized. `snapshot` retains the original source and prefix for this kind of terminal comparison:

```sh
python3 -m calculus.generative_branch snapshot branch.json calculus/examples/generative-branch-cut.json \
  --event 0 0 1 --event 1 0 0 --grant 0 0 1 -o done-true.json
python3 -m calculus.generative_branch snapshot branch.json calculus/examples/generative-branch-cut.json \
  --event 0 0 0 --event 1 0 0 --event 0 0 1 --grant 0 0 0 -o done-false.json
python3 -m calculus.generative_branch compare done-true.json done-false.json
python3 -m calculus.generative_branch compare done-true.json done-false.json --all-cuts
```

The numeric status-only terminal row lacks the source and prefix needed to reopen a terminal. Both neutral snapshots and full pending offers are valid comparison inputs. The CLI rechecks the displayed header of each offered screenshot. Add `--words` to inspect the underlying CakeML report. [Behavior for every suffix](../hol/demandFrustumScript.sml) · [Witness readback](../attic/hol/demandFrustumDiagnosticScript.sml) · [Representative selection](../hol/demandFrustumPartitionScript.sml)

## Source format

| Field | Meaning |
| --- | --- |
| `spine` | Slot arities in declaration order, oldest first. The native ground fragment supports `"key"` and `"ticket"` here. |
| `declarations` | The raw wire declarations, **newest first**. Each declaration is interpreted in its own older prefix. |
| `frame` | An object with `key`, `permit`, `destination`, and `callback` expressions. Slot 0 names the newest binding. The last two expressions have the incoming reply at slot 0. |
| `values` | One natural per spine entry, **oldest first**. The declaration on a ticket identifies its owning key. |
| `home`, `clock` | The initial Boolean port and a list of Boolean clock steps in traversal order. |

The arity atoms are `"key"` and `"ticket"`. Compound arities are `["arrow", a, b]` and `["product", a, b]`. Forms are `"name"`, `["reply", k]`, `["pi", A, B]`, and `["sigma", A, B]`. The second form of a product or sum can refer to its bound input.

| Expression | Operands |
| --- | --- |
| `["slot", n]` | De Bruijn index counted from zero. |
| `["lam", A, body]` | Argument form and body under the binder. |
| `["app", a, f, x]` | Argument arity, function and argument. |
| `["pair", B, x, y]` | Second component's form under the first binder, then both component expressions in the original scope. |
| `["first", b, p]`, `["second", a, p]` | Arity of the omitted component and the pair. |
| `["as", t, A]` | Expression and its claimed form. |

The JSON adapter supplies constructor syntax to a closed safe Agda module. The same kernel that checks the metatheory decides whether the image opens and computes the output words. At the native stage the grant facts are explicit trusted-cut inputs. The finite worker represents key identifiers, tickets and a two-port clock; richer semantic worlds stay in the metatheory. [Wire decoder](../attic/cubical/GenerativeWireImage.agda) · [Selector extraction](../attic/cubical/GenerativeNativeImage.agda)
