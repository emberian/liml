# Resident calculus

The source term `let #0 in seal(101, #2, #0)` can travel with its open context. In `quote-ground.json`, the context supplies a question `q` and a proof of `Ground(101, q)`. The let introduces one more binder. The question moves to index 2 inside the body, while the newly bound proof is at index 0.

```sh
python3 -m calculus.check calculus/examples/quote-ground.json > /tmp/ground-quote.json
python3 -m calculus.check calculus/examples/install-ground.json --quote /tmp/ground-quote.json
python3 -m calculus.check calculus/examples/convert-ground.json
```

`quote` checks and emits an open term with its telescope and declared result type. `instantiate` checks that package again using the caller's evidence, checks every supplied argument in dependency order, and checks the substituted result type. Substitution under let lifts open arguments. `run` accepts the same data with a closed destination and returns the evaluated natural number. The `check` judgment compares type syntax exactly. `check-convert` allows the index conversion formalized in `residentConvertedTyping`. The example checks a proof of `Ground(101, 13)` at `Ground(101, 6 + 7)`.

Each context and argument list is newest first. A variable in a context entry refers to that entry's older tail. The declared result and the term refer to the whole context. A let body's variable 0 refers to the let-bound value. A type is `"Nat"` or `{"ground": [root, statement]}` with two natural-valued terms. Terms are single-key objects with `var`, `lit`, `add`, `let`, `known`, or `seal`. A `known` literal cites three naturals, the root, statement and proof. A `seal` checks the indices on an existing evidence term.

## Carry a generative request between vats

A closed Agda symbol of type `List ℕ` can supply the image words. The exporter checks its type in a safe wrapper and normalizes it with Agda. The native worker opens the image at issue, then reopens the saved offer when a new reply and a new fact table arrive. Only the export step needs Agda and cubical-0.9.

```sh
python3 -m calculus.generative_frame export cubical/GenerativeNativeImage.agda example -o image.json
python3 -m calculus.generative_frame issue image.json --fact 0 10 4 --fact 1 10 5 -o offer.json
python3 -m calculus.generative_frame deliver offer.json --reply 9 \
    --fact 0 10 4 --fact 1 10 5 --fact 1 10 9 --fact 0 10 8
```

The result `[3,10,10,9,8,8,3]` records the source and destination keys, remote reply, transported reply, callback output and clock code after the success tag. Omit the current fact `(0,10,8)` and the worker returns `[2]` with exit status 1. Malformed input at the native boundary returns `[0]`. A refusal preserves any existing output file. Use `-I DIR` for additional Agda module roots and `CUBICAL_DIR` for an unregistered cubical-0.9 checkout. An exported list can also come from a trusted hand-written module. Native checking still runs over its contents.

For a frame authored as an untyped tree, the `compile` command takes JSON and invokes the Cubical source checker. [Source grammar and a complete example](GENERATIVE-FRAMES.md)

## Run a resident on a Candle receipt

Use a saved capture containing `claim.json` and `certificate.json`. To produce one with the repository's two vats and a configured Candle backend, run the first command with a fresh directory.

```sh
python3 examples/transport_checkpoint.py capture /path/to/capture
python3 -m calculus.check calculus/examples/run-receipt.json --receipt /path/to/capture
```

The source program is open over a root, a statement and its proof. The importer replays the certificate in Candle, binds those three arguments, and submits the closed installation to the checker. The returned `value` is the proof's event SHA-256 encoded as a natural. Here the statement identifier hashes a versioned tuple of the full observation scope, case table and candidate. Two different candidates therefore name different membership statements. The root is the historical root in the owner's claim. Present write authority is checked separately by regraft.

For mathematical examples, `facts` explicitly supplies a finite table of assumed triples. `--receipt` instead constructs its table from the checked export and fills the `$root`, `$statement` and `$proof` slots in the JSON. The HOL4 theorem for a successful closed execution at a ground type gives membership of the evaluated root, statement and result in that table. Binding a byte-level Candle export to those naturals uses the host importer and hash.

`rc_inst_check_sound` types the substituted body, `rc_run_inst_exact` characterizes every successful return, and `rc_run_ground_receipt` establishes the membership property. The converted checker proves `cv_decide_exact`. [Exact checking and execution](../hol/residentCheckerScript.sml) · [Converted typing](../hol/residentConvertedTypingScript.sml) · [Wire adequacy](../cake/calculusPacketCanonicalScript.sml)

## Replay and inspect

The normal static entry sends the numeric packet to the packaged worker. With the HOL4 and CakeML source trees built as described in the repository README, set `HOLDIR` and `CAKEMLDIR` and pass `--backend hol` for HOL4 evaluation. The CLI exits with status 0 on acceptance, 1 on a refused judgment and 2 on an input or backend error. JSON notation is read by Python. The wire decoder, context checking, substitution and evaluation have HOL4 definitions.

The finite dock model has a separate effect-program evaluator. An offline registry can see the same public cut after two different trips. The journey through the larger fiber can leave an extra checked row in the resident's private journal.

```sh
python3 -m calculus.run calculus/examples/await-growth.json --registry offline --start direct
python3 -m calculus.run calculus/examples/await-growth.json --registry offline --start visited
python3 -m calculus.run calculus/examples/await-growth.json --carry calculus/examples/branch-histories.json
```

`--carry` executes the authored prefix on every branch, then enters the continuation with the prefix's answer in variable 0. The two histories in this file both return 23 at the same public cut. After the fiber grows, the direct branch parks on ticket 1 and the visiting branch writes 23 using the extra row in its proof journal. Suspended or refused prefixes have no resumption. The default registries for the prefix and continuation are online and offline, respectively.

`calculus.run` evaluates the authored effect program in HOL4 and reports each trace, outcome and final write. These runs exercise the finite dock semantics. The SQLite vats and Candle verifier are exercised separately by the repository's transport example.

## Convert a request key under an observable clock

```sh
python3 -m calculus.check calculus/examples/convert-request.json
```

The request has an open key `q + 1`. The destination uses `1 + q`. The checker compares them for every value of `q`, then evaluates the key in the supplied environment. With `q = 12` both name statement 13. The example starts at port 0, crosses two swaps, and returns to port 0. The continuation seals its warrant and its reply at their respective indices, then returns the clock code. The result contains `key = 13`, `port = 0`, `clock_code = 7`, and `value = 7`. Set `suffix` to `[]` and the same continuation returns 1. Both executions use the same evidence table and result type.

A clock has a starting port, the previously carried `prefix`, and the proposed `suffix`. Each step is `"idle"` or `"swap"`. A warrant ticket must be admitted under the pair (port, key), and a reply ticket under (2 + port, key), at both the end of the prefix and the end of the full route. To run the example across a single swap, the destination additionally needs the rows `[1, 13, 41]` and `[3, 13, 23]`. This operation models a caller-supplied fact profile at the two ends of a finite transport.

The continuation’s newest-first telescope contains the reply, the warrant, the code of the entire clock, the live port, then the ambient natural variables. Before entering either let binder, `var 0` has type `Ground(2 + port, key)` and `var 1` has type `Ground(port, key)`. Each let shifts the outer variables by one. The code of an empty clock is 1. Prepending a step doubles the code of the tail and adds 1 for a swap or 0 for an idle. The checked continuation can therefore observe even an idle step or a pair of swaps. [Request semantics](../hol/requestTransportScript.sml)

The optional top-level `schedule` selects what the continuation observes. The default `"exact"` sends the steps in their authored order. With `"exchange"`, the JSON frontend puts idles before swaps within the prefix and within the suffix. Keeping the cut between the two words preserves both ports where evidence is checked. For example, with `["swap", "idle"]` on both sides of the cut, the exact observation has code 21 and the exchange observation has code 26. Both runs go from port 0 through port 1 back to port 0 and need the same four evidence rows. The continuation above returns its observed code in each run.

A prefix or suffix may itself contain a list of words. Use this form to retain cuts from previous transports. For example, in exchange mode the archived prefix `[["swap"], ["idle"]]` has code 5 with an empty suffix. The flat prefix `["swap", "idle"]` is a single block and has code 6. Moving a cut can change what the continuation returns. In exact mode both spellings have code 5.

The wire carries the two chosen words for its prefix and suffix. The clock code in a receipt records their concatenation and omits the boundaries. Keep the authored blocks to recover the original order and cuts on a later transport. This policy identifies binary schedules with the same two counts in each corresponding block. Establishing a homotopy between two source-language reductions additionally requires an independence square for their actions.

## Carry a warrant forward and a reply back

```sh
python3 -m calculus.check calculus/examples/transport-request.json
```

`transport-request` takes a warrant held at the source and a reply received at the destination. A swap exchanges the two tickets in each adjacent even/odd pair, and an idle preserves each ticket. The kernel carries the warrant along the suffix and pulls the reply back along it. Admission requires the appropriate warrant and reply in the evidence tables at both ports. The continuation runs in the source context with its returned reply, original warrant, full observed clock, source port and ambient values. The optional `schedule` has the same block semantics as `convert-request`.

In the example, statement 13 travels from port 0 to port 1. Warrant 100 arrives as 101. The destination supplies reply 201, which the continuation receives as 200. It seals the source warrant, then returns the source reply as a value of `Ground(2 + source_port, q + 1)`. The receipt reports `source_warrant = 100`, `warrant = 101`, `source_reply = 200`, `reply = 201`, and `value = 200`. The ticket permutation describes this two-port model. [Ticket transport](../hol/requestTicketMoveScript.sml)

## Resume a request whose fiber has grown

```sh
python3 -m calculus.check calculus/examples/grow-request.json
python3 examples/growing_request.py
```

The first command reports `awaiting` with cases `[7, 9]` and exits with status 1. The second parks a request in an owner vat, obtains callback code from an immutable publication in another vat, and reopens both SQLite journals. To stop after the donor answers and resume in another process, run the following with a fresh capture directory.

```sh
python3 examples/growing_request.py --capture /tmp/liml-growth
python3 examples/growing_request.py --resume /tmp/liml-growth
```

In `grow-request`, an old case carries its original open term and clock word. The `fresh` list declares new case names. A donor supplies a term and word for a fresh case. Each pair in `seams` names an old case and a fresh case whose computations must agree. Numeric names belong to their respective sides. A callback runs with the same five groups of arguments as `transport-request` and the common result `type` can depend on them. The branch word runs after the common suffix. The archived schedule acts separately on each block of each word.

Omitting `select` checks the whole family. The kernel typechecks the available bodies, checks seams whose two ends are present, and reports the remaining names in declaration order. `ready` means every declared fresh case has a body and every specified seam agrees. Adding `"select": {"old": 2}` immediately runs the archived continuation. Selecting an absent fresh case asks for just that case. Once it arrives, the kernel checks its body and its incident seams. Execution rechecks the transported warrant and reply against the current cut. Even a ready family can refuse a turn when either ticket has been revoked. [Kernel judgments](../hol/requestGrowthScript.sml)

Old case 2 returns the clock through `var 2`. Its seam to fresh case 7 admits the same word with the body `0 + var 2`. A donor who returns the constant 3 agrees on this particular run and fails the open equation at the seam. The kernel checks agreement for every valuation of the callback variables using the resident affine equational calculus. It also checks equality of the observed words, so two routes to the same port can disagree at a seam. A conflict reports the first failing pair in the declared order. [Open callback equations](../hol/requestGrowthSeamScript.sml)

To supply a candidate from the archive itself, add `"inherit": [[2, 7]]`. This source form copies case 2’s entire callback, including its clock word, to fresh case 7. It compiles to the same packet as explicitly donating that code. Selecting fresh case 7 now returns 3 without contacting a provider, while the family plan still asks for case 9. Each copy must name a declared seam. If a second old case meets case 7, the copied code must also agree with that old case. Execution still requires the source and destination ticket facts at the current cut. HOL4 proves that for a missing case with an old endpoint, some supplied body can keep the family plan valid at a given cut exactly when copying that old row can. This includes plans that still await other cases. [Copy admission and completeness](../attic/hol/requestGrowthCopyScript.sml)

Fresh case 9 has no seam and can supply a different continuation. In the two-vat run its donor sends `var 2 + 10` with the word `["swap", "idle"]`. The exact schedule returns 15, and the exchange schedule returns 16. Both reach port 1 with warrant 101. Between the donor's answer and delivery, the owner removes the fact admitting that warrant. The first delivery records a refusal. Restoring the fact lets a later owner turn execute the retained code. Replaying the first delivery retrieves its original refusal, and the branch journal records one completed return. The evidence in this example is a finite, owner-managed fact table in a trusted mesh. [Two-vat run](../examples/growing_request.py) · [Durable callback protocol](../runtime/growing_requests.py)

## Carry a suspended conversion to another cut

The example seals the comparison of `q + 1` with `1 + q` after evaluating both at zero. Its saved prefix is `[1]`. One basis observation remains because the key has one lexical variable. The receiving vat verifies that prefix against both saved programs and checks the remaining coordinate. For example, replacing the right key with `1 + q + q` in the capture source still produces `[1]`. The continuation then refuses to issue because the two keys return 2 and 3 at the unit assignment. [Key cuts and their composition](../hol/dependentFrameKeyScript.sml)

```sh
python3 -m calculus.check calculus/examples/capture-conversion.json > /tmp/liml-captured.json
python3 -m calculus.check calculus/examples/resume-conversion.json --frame /tmp/liml-captured.json
python3 -m calculus.check calculus/examples/issue-conversion.json --frame /tmp/liml-captured.json > /tmp/liml-issued.json
python3 -m calculus.check calculus/examples/return-conversion.json --frame /tmp/liml-issued.json
```

The second command reports `awaiting` for case 3 and exits with status 1. Case 3 was absent from the capture. Its donor in the issue judgment supplies the clock word `["swap"]` and a callback that binds evidence 501 for statement 77 at root 9, then returns the pulled-back reply. The binding shifts the reply variable from 0 to 1. The seam to old case 2 checks both clock words and agrees with its simpler callback on every valuation. The resulting offer is `[13, 0, 1, 3, 100, 101]` (key, source port, destination port, observed clock, source warrant, destination warrant). The recipient can issue with the two warrant facts alone. The returned frame fixes the selected callback, transported warrant, observed clock and dependent result family before any reply arrives. [Suspension and issuance](../cake/dependentFrameServiceScript.sml)

The last command supplies the actual destination reply, 203. The native worker admits it at `Ground(3, 13)`, pulls it back to 202 at `Ground(2, 13)`, and runs the callback in the source context. The returned value is 202. The displayed `type` is the archived open result family over that context. Remove `[1, 13, 101]` from the return cut to see `missing-facts` with just that triple. Remove `[9, 77, 501]` instead and the result names the new callback’s outstanding evidence. Issuance succeeded without that triple. Even though both callbacks compute the same value, the new source program carries an extra premise when its body runs. Passing the issued frame at another cut rechecks both endpoints, the concrete reply and the callback evidence. The entire worker image is carried in the JSON word list. Facts used by the producer belong to its historical cut and must be supplied afresh by the receiver. [Evidence selection](../hol/dependentFrameScript.sml) · [Flight wire format](../cake/dependentFlightWordsScript.sml)

For a synchronous return, `resume-conversion` uses the request’s archived reply value. For an externally obtained reply, `issue-conversion` and `return-conversion` split the send and return. Without a selector or extension, opening uses the selection baked into the frame. An extension supplies a new selector (`null` asks for a plan) and can append fresh cases, donor programs and seams. Each new donor word can be materialized under `extension.schedule` (`exact` or `exchange`). The archive already contains its original scheduled words. Issuance requires a selected branch. [Authored judgments](conversion.py) · [Two-vat handoff](../examples/halfway_conversion.py)

## Receive typed fields after a reply

A custodian can attach a finite program for receiving further fields to a completed conversion. The original callback and its result type were fixed at issue. The first field checkpoint seals the new program alongside that issued request and its actual reply. In the example, the native conversion pulls the first reply 203 back to 202. The field program asks for a natural named `statement`. If the sender chooses 0, the program returns the original clock code. Otherwise it asks for a witness at `Ground(8, statement)` and returns that witness at the same type. Choosing 42 therefore produces the address `["ground", 8, 42]`; choosing 43 produces a different query from the same source.

```sh
python3 -m calculus.check calculus/examples/capture-conversion.json > /tmp/liml-captured.json
python3 -m calculus.check calculus/examples/issue-conversion.json --frame /tmp/liml-captured.json > /tmp/liml-issued.json
python3 -m calculus.check calculus/examples/open-fields.json --frame /tmp/liml-issued.json > /tmp/liml-fields.json
python3 -m calculus.check calculus/examples/finish-fields.json --frame /tmp/liml-fields.json
```

The third command supplies 42 and writes a portable checkpoint with `received_fields: [42]`. The last command supplies 77. The returned `value` is 77, its closed `address` is `["ground", 8, 42]`, and the nested `receipt` records the original conversion result 202. Removing `[8,42,77]` reports that exact field deficit. Removing `[1,13,101]` instead reports `conversion-blocked` with the revoked destination warrant in its cause. Each reopening checks the old conversion and every consumed field at the receiving cut. The archive carries the answer, chronological field values, complete schema and issued request. [Cut semantics](../hol/replyProtocolCutScript.sml) · [Typed native return](../cake/replyProtocolServiceScript.sml)

| Schema | Meaning |
| --- | --- |
| `{"read":{"type":A,"as":"x","then":p}}` | Ask for a value of A, then bind it in p. The name is optional. The type A is checked before introducing x. |
| `{"if":{"equal":[a,b],"then":p,"else":q}}` | Compare two natural terms and continue in one arm. Both arms must typecheck. The current path determines which evidence is demanded. |
| `{"return":{"type":A,"term":t}}` | Evaluate t at A under the received fields and original conversion. The worker returns the concrete type address with the value. |

Use `{"var":"x"}` for a named binding. The five base names, newest first, are `result`, `source_reply`, `source_warrant`, `clock` and `source_port`. Numeric de Bruijn indices can also refer to captured ambient locals below them. Each read extends the scope of its continuation, and an inner name can shadow an outer one. A term-level let shifts all outer variables in its body. The compiler resolves names to the same wire terms as explicit numeric indices. [Source notation](reply.py)

### Which edits preserve every observable reply?

The HOL4 judgment `rpd_same G vs p H ws q` compares two field programs in their respective typing contexts and captured environments. A future sender can choose any sequence of natural field values, and a receiving vat can supply any finite table of facts. For each such pair of choices, the observer sees an invalid protocol, the ordered list of missing evidence, a next field address, or a returned address and value. This judgment starts with the environment supplied by the original conversion. [Public observation](../hol/replyProtocolObservationScript.sml)

Build the examples from the repository root with a built HOL4 checkout in `HOLDIR`.

```sh
cd hol
"$HOLDIR/bin/Holmake" --nolmbc -j1 replyProtocolEditsTheory.uo
"$HOLDIR/bin/hol"
```

```sml
load "replyProtocolEditsTheory";
load "replyProtocolCompareLib";
open replyProtocolEditsTheory replyProtocolDecisionTheory;
val agreement = DB.fetch "replyProtocolEdits" "rpe_affine_all_words_and_cuts";
val verdict = replyProtocolCompareLib.COMPARE
  ``rpd_same [] [] (rpe_late 100000000000000000039 4)
            [] [] (rpe_late 100000000000000000039 5)``;
```

The agreement theorem allows replacing the guard `x = 75` with `x + x = 150` even though one arm opens a dependent ground field. In the second example the solver recovers the two readings `[100000000000000000039, 100000000000000000040]`. At an empty cut both programs ask for the same evidence. Admit `(8,42,77)` and the first program returns 4 while the edit returns 5. The `Different` verdict contains the readings, the actual fact table, evaluations of both screens, and a proof that all shorter inputs agree at every cut. The example `rpe_visible_missing_fact` separates another pair immediately at the empty cut, where each requests a different premise. [Checked edits](../attic/hol/replyProtocolEditsScript.sml)

For every pair of finite schemas, HOL bounds the length of a distinguishing word by their maximum nested read depth. At any given word, the empty table exposes missing evidence and the concatenated demands of both programs expose the event after admission. Agreement at these two cuts implies agreement at every cut. Reading values range over all naturals. For closed instances whose descriptor comparison normalizes to Presburger arithmetic, the tool decides each arity by a checked arithmetic proof and extracts satisfying coordinates by narrowing existential bounds. An unsupported HOL expression raises a solver error. The depth and two-cut completeness theorems hold independently of that ML normalization step. [Decision theorems](../hol/replyProtocolDecisionScript.sml) · [Proof-producing interface](../attic/hol/replyProtocolCompareLib.sig)

### Observe a partial reply across future fact donations

```sh
python3 examples/future_certificates.py --backend native
```

The example has one natural-number hole. A field held at ground address `(3,7)` carries the value `11`. A later field carries the hole's value. One continuation returns that value. Filling the hole with 0 or 9 gives the same request for evidence at the empty cut. Donating `(3,7,11)` releases two different returns. Every donation that separates these two fillings must include that fact. A second continuation returns 7 for every filling. Its receipt describes both the return and the evidence still needed to see it. [Runnable source](../examples/future_certificates.py)

The checker accepts `op: "verify-hole-future"` with a `schema`, the captured `context` and numerical `locals` (newest first), an `arity`, a chronological list of `slots`, and a `certificate`. Slot expressions share the same `arity` natural variables. Repeating `{"var":0}` in two slots makes them depend on the same filling. The schema sees its captured locals and the names bound by its own `read` instructions.

- A `separator` supplies `left` and `right` fillings, a `donation` of fact triples, and the two claimed `screens`. Acceptance checks both screens and establishes the least separating donation for those fillings.
- A `uniform` certificate supplies one `seed` filling and lists `branches`, `impossible`, or both. Guard addresses start at 1. In `branches`, child `2*i` selects equality at guard `i` and `2*i+1` selects inequality. In `impossible`, name the guard itself when its equality cannot hold. Each address `i` appends the ordinary selector `2*i+1` to the archive. At each visited guard with a selected child, the receiving worker must justify omitting the other arm. With neither child selected it checks both arms. Acceptance establishes the same next screen for every filling and every further fact donation. A refusal leaves uniformity open. [Certificate semantics](../cake/holeFutureWireScript.sml)

For example, a schema reads a natural `x` and tests `x = x + 1`. Its unequal arm tests `x + x = 1`. The certificate `{"uniform":{"seed":[0],"impossible":[1,3]}}` asks the kernel to rule out both equalities. The kernel checks the arithmetic when the archive arrives. The result is 7 for every natural filling. [Source request](examples/future-affine.json)

In the two-hole example, the first guard compares `x` with a captured bias. On its equal arm the worker knows `x = 2`, so it can rule out `x + 2*y = 3`. The other arm uses `x + y ≠ y + x + 1`. Both produce 21 at ground address `(3,9)`. At the supplied cut the only unpaid fact is `(3,9,21)`. Removing the captured local’s warrant `(11,4,5)` prevents entry. Removing `(6,1,2)` leaves a debt on only one arm, so the two partial observations differ. Changing the bias to 1 makes the proposed omission false at `x = y = 1` and the worker refuses the claim. Run `python3 -m calculus.check calculus/examples/future-affine-context.json` to inspect the descriptor and archive. [Source request](examples/future-affine-context.json)

After substituting the natural values learned on the current branch, the receiver compares the two affine forms. Different constant residues modulo the gcd of the coefficient differences rule out equality. A strict inequality at zero that all remaining coefficients preserve also rules it out. This calculation decides natural solvability when at most one variable still has unequal coefficients across the two sides. The uniform program that tests `4*x + 6*y = 2` exhibits the boundary: it always follows the unequal arm, but a positive proof for the checked example still fails. [Single-coordinate completeness](../attic/hol/holeAffineGuardExactScript.sml) · [Uncertifiable uniform example](../attic/cake/holeAffineForecastExampleScript.sml)

On the donor side, `holeFutureExportLib.POSITIVE_AUTO source` computes a seed and branch addresses from the archived protocol and offers those words to the ordinary receiver. `FUTURE_AUTO source` also runs the HOL classifier and uses its witness. The zero seed and synthesized addresses return a given descriptor exactly when some accepted positive certificate returns it at the same source and cut. An exported certificate includes the acceptance theorem for its exact word list. Previously accepted ordinary and flight-bound archives keep their original wire behavior at every cut, including refusal if a receiver withdraws evidence. [Sender API](../cake/holeFutureExportLib.sig) · [Completeness of synthesis](../attic/cake/holeFutureAutomaticCompleteScript.sml) · [Wire compatibility](../attic/cake/holeForecastWireCompatibilityScript.sml)

Each verdict includes an `archive` of natural words. Send `{"op":"verify-hole-future","archive":[…]}` to a vat. The recipient checks it against its current cut and reports the `cut_version`. If the receiver has already admitted `(3,7,11)`, the original separator is refused because the two returns now differ with an empty donation. The uniform archive still yields 7 and its unpaid list is empty. The standalone checker accepts an explicit `facts` list for exploring a particular cut. [Vat operation](../runtime/resident.py) · [HOL4 archive exporter](../cake/holeFutureExportLib.sig)

An accepted uniform archive can travel unchanged through any number of donations. The receiving checker keeps its event and removes paid facts from its ordered list of obligations. This holds equally for a flight-bound certificate. Replacing a cut can revoke support. The same proof then succeeds exactly when the lexical context and its grounded locals remain supported, every branch checked by the certificate yields the new seed descriptor, and the pinned flight (if present) is funded. [Compiled transport laws](../cake/holeFuturePositiveTransportScript.sml)

For a separator, keep the original pair of fillings. A sender can re-evaluate that pair against a replacement cut and issue a new archive with the least distinguishing donation and both current screens. A reply of `HFRJoined` means that **every** further donation at that cut leaves this pair observationally equal. For example, two runs can both return 42 while awaiting evidence at different addresses. Paying for just one changes what distinguishes them. Paying for both erases the distinction; withdrawing the facts can restore it. Even the order of missing facts is observable: when those lists are `[A,B]` and `[B,A]`, either singleton permanently erases the difference under further donations. There are two minimal payments here. [Archive transport](../cake/holeFutureArchiveTransportScript.sml) · [Checked return-42 example](../cake/holeFutureRecutExampleScript.sml) · [All minimal erasing payments](../attic/hol/holeFutureOrderScript.sml) · [Flight-bound reissue](../cake/framedFuturePairExecutionScript.sml)

In HOL4, call `holeFutureReissueLib.REISSUE Ordinary {cut,archive}` or use `Framed` for a pinned field checkpoint. An issued result includes the new literal bytes and a theorem that the compiled vat accepts them. `RECHECK` takes that issue theorem across another cut. For a long-lived screenshot, retaining the enclosing source or frame and the two length-prefixed fillings is sufficient even across a cut that joins or rejects them. The recovery theorem reconstructs the same sequence of verdicts for any finite list of receiving cuts. [Sender API](../cake/holeFutureReissueLib.sig) · [Calling examples](../cake/holeFutureReissueExampleScript.sml) · [Checkpoint recovery](../attic/cake/holeFuturePairCheckpointScript.sml)

Two ready-to-send requests contain the literal archive words exported by HOL4. The separator fills an unknown field with 0 or 1. A later field already holds 11 at address `(4,8)`. Admitting that one statement reveals returns 3 and 9, and every separating donation must include it. The uniform archive uses selector 7 to rule out an unreachable branch through a repeated comparison. With premise `(6,1,2)` present, every natural filling yields the result 21 at ground address `(3,9)` as soon as `(3,9,21)` arrives. [Separator archive](examples/future-separator.json) · [Uniform archive](examples/future-uniform.json) · [Export theorems](../cake/holeFutureExportScript.sml)

Run the two-vat transfer with a fresh journal directory. It sends both archives to a recipient with different evidence, reopens both vat processes, and reads the certificates against the persisted cuts.

```sh
python3 -B examples/future_certificates.py --transfer /tmp/liml-future-vats
```

### Compare what two stored continuations let a client do

Give each archive its own receiving cut. A client sees the current public screen, can donate facts to both receivers, and can choose its next numerical send from the whole sequence of screens it has seen. A difference can be as small as one receiver admitting a send that the other refuses. At a shared field, the game first checks the least donation that exposes the field on both sides. It then checks which sends each receiver admits there, and computes the least additional evidence that lets *both* continue after a chosen send. This covers every larger common donation, including choices made in response to intermediate screens. [One-round law](../hol/replyExperimentRoundScript.sml) · [Full game](../hol/replyExperimentGameScript.sml)

For a finite menu of send values, `rem_compare menu left fs right gs` returns a shortest distinguishing experiment, agreement for every adaptive client using that menu, or a flag identifying each unavailable archive. Shortest counts attempted sends. Donations are unrestricted and cost no sends. The search bound comes from the shallower of the two remaining programs after replaying their captured histories. A compiled equality-guard dialect also derives a finite menu that covers all natural sends. [Archive comparison](../cake/replyExperimentMachineSearchScript.sml) · [Source dialect and completeness](../attic/hol/replyExperimentCoverDecisionScript.sml)

For unrestricted numerical sends, the HOL4 sender accepts the ordinary field archive words. For example, given closed HOL terms `left_words`, `right_words`, `left_cut` and `right_cut`, call

```sml
replyExperimentArchiveLib.COMPARE
  {archive=left_words, cut=left_cut}
  {archive=right_words, cut=right_cut}
```

`Same` supplies a kernel proof that both archives produce the same public transcripts for every finite feedback client. `Different` supplies a concrete move tape and a checked transcript of opcode-32 observations from each archive. `Unavailable` carries the two admission calculations and identifies an archive that could not be read at its receiving cut. The symbolic solver issues a verdict when its word predicate reduces to a decidable Presburger query. If arithmetic normalization cannot close a query, the call raises `HOL_ERR` and leaves the comparison undecided. [Sender interface](../cake/replyExperimentArchiveLib.sig) · [Archive calls and recorded theorems](../cake/replyExperimentArchiveExampleScript.sml)

One pair agrees on every experiment whose sends are drawn from `{0,1,2}`. With unrestricted sends, one continuation returns 7 and the other 0 exactly when their first two inputs satisfy `y = 17 + 2x`. Their third input `z` needs the fact `(5,x+y,z)`. The solver produces `Send 0; Send 17; Donate [(5,17,0)]; Send 0`. Both sides see that donation, and the worker releases different results. [Counterexample family and symbolic proof](../hol/replyExperimentSymbolicExampleScript.sml)

### Check futures of a particular field checkpoint

`verify-framed-future` asks what a partially received reply can still do. Supply a field checkpoint and describe only its future fields. The worker recovers the received prefix, the actual conversion reply, its result, the original warrant and the clock from the checkpoint. A certificate can therefore use an observation that already happened without letting its sender substitute a different history.

The earlier field example saved statement 42 in `/tmp/liml-fields.json`. The next field is a proof at `Ground(8,42)`. Complete it with 77 or 78 at the supplied cut and the two runs request different evidence, respectively `(8,42,77)` and `(8,42,78)`. The check returns `separator` with an empty donation. Its output contains the entire portable claim. [Authored certificate](examples/framed-separator.json)

```sh
python3 -m calculus.check calculus/examples/framed-separator.json --frame /tmp/liml-fields.json > /tmp/liml-future.json
python3 examples/framed_future.py
```

To author a claim in a vat, send `{"op":"verify-framed-future","branch":40,"revision":1,"arity":1,"slots":[{"var":0}],"certificate":...}` with a uniform or separator certificate. The vat recovers that open revision from the original field turns, even after a later turn has settled the branch. Send `{"op":"verify-framed-future","archive":[...]}` to inspect a donor’s claim at your current cut. Add `"branch":40,"revision":1` to verify it for your specific continuation. The native worker checks the donor archive and the vat compares its complete canonical field words with the historic local checkpoint. A `frame-mismatch` reports the offset within the field archive, the expected and actual words, and both lengths. The returned `pin` identifies the branch the receiving vat consulted. Several custodians can hold the same checkpoint words. A missing warrant on a matching flight yields `conversion-blocked` with the exact missing facts. These inspections leave the branch available for ordinary use. [Journal replay](../runtime/field_audit.py) · [Wire semantics](../cake/framedFutureScript.sml)

The two-vat example sends the same sensor reading 47 through two actual flights. Both return 203 at port 1 with the same warrant and callback result. On the swap–idle path (clock 5), later choices 0 and 9 return 47 and 56. On the idle–swap path (clock 6), the worker verifies that every natural choice returns 47. Withdrawing the destination warrant blocks both claims. The receiving vat can reopen them after a restart and regrant, then settle each branch to the predicted value with the source offline. A second field program asks for a natural at both revisions 0 and 2. The later archive ends in the complete earlier archive, yet a donor certificate for revision 2 is refused at revision 0 because their recorded input counts differ. [Two-vat example](../examples/framed_future.py)

## Program a conversion over its history

```sh
python3 -m calculus.script calculus/examples/historical-conversion.json --compile
python3 -m calculus.script calculus/examples/historical-conversion.json --fuel 2 > parked.json
python3 -m calculus.script calculus/examples/historical-conversion.json --checkpoint parked.json
python3 examples/historical_conversion.py
```

The source contains a `grow-request`, a `program`, and optional live `facts`. The first action captures a lexical prefix at key 7. The next issues an idle callback for fresh case 42. A third action selects the older capture and issues a swap callback for the same case. The script reads clock 2 from the first offer and clock 3 from the second, chooses destination reply 21, and returns 20 in the source context. Replacing the second callback’s swap with an idle selects reply 30 and returns 30. [Editable script](examples/historical-conversion.json)

| Source | Execution |
| --- | --- |
| `"id"` | Finish this expression. |
| `{"seq":[p,q,…]}` | Run the expressions in order. |
| `{"do":[phase,action]}` | Attempt the action on the selected historical frame under the current facts. |
| `{"if":[phase,field,value,yes,no]}` | Take the first branch when the selected frame exposes the given word at that zero-based field. An absent field takes the second branch. An absent frame stops with `missing-cut`. |

Use `"now"` for the newest frame and `{"past":0}` for its predecessor. Each successful action adds one frame. `{"capture":n}` checks a prefix and `{"return":a}` submits the destination reply. `{"reload":"keep"}` and `{"issue":"keep"}` use the captured request as written. In place of `"keep"`, supply an overlay with a `select` field and optional `fresh`, `donors`, and `seams`, using the grow-request notation. The request’s clock schedule applies to all donations. Captures expose `[5, …checked]`, offers expose `[7, key, sourcePort, destinationPort, clockCode, sourceWarrant, destinationWarrant]`, and terminal frames expose the worker’s result words.

The compiler emits forward jumps between ordinary opcode 33 rows. Fuel pays for attempted actions. A checkpoint retains the chosen continuation, the complete frame history, and the action path. The printed `trace` presents committed transitions in execution order. Use `--facts PATH` to supply a JSON list of triples at the next cut. A denied action spends one fuel and leaves its instruction ready for another attempt. [Compiler and reduction theorem](../hol/conversionSourceCodeScript.sml) · [Worker admission](../cake/conversionScriptWireScript.sml)

The two-vat example transfers the suspended program at PC 2. The receiver issues from an older frame, withdraws a warrant, and receives the missing-fact result at PC 5. A restarted receiver restores the warrant and finishes without contacting the sender. Run `python3 examples/historical_conversion.py --capture DIRECTORY` followed by `--resume DIRECTORY` to separate the two sessions. A retry of the same journal revision returns its recorded result. The next revision uses the receiver's current facts. [Two-vat example](../examples/historical_conversion.py)

## Publish a partially applied conversion function

```sh
python3 examples/portable_conversion_function.py
```

The example publishes a function that chooses between two scripts by reading field 4 of the receiving vat’s live offer. The author forms a curried selector with an empty capture pool and a separate script that returns 21 against a captured swap offer. Applying the selector to that script in the author’s vat produces the transported closure of type `Script → Script`. A second author supplies the other script, which returns 30 against a captured idle offer. Each author calls their own capture `{"cap":0}`. Applying the function relocates those references into the combined capture pool. The returned script runs against the receiver’s current facts through opcode 33. [Executable example](../examples/portable_conversion_function.py)

| Receiver’s live clock | Selected offer | Result without the swap warrant |
| --- | --- | --- |
| Idle (2) | Swap offer captured by the function’s author | The return reports missing fact `[1,7,13]`. Restoring it lets reply 21 return 20 at its source. |
| Swap (3) | Idle offer captured by the argument’s author | Reply 30 returns 30 under the same revoked cut. |

The outer lambda in the example binds the saved script and the inner lambda binds the argument. Inside the inner body, `{"var":1}` selects the outer binding and `{"var":0}` selects the inner one. The guard’s `{"addr":"now"}` reads the application’s live history. A `{"do":[{"addr":{"cap":0}},{"return":21}]}` action selects the captured frame even when the receiver has its own offer at the head of that history.

To work with the same two values as files, capture the swapped and idle frames from the historical conversion script. The chooser and its two arguments are separately authored expressions. [Curried chooser](examples/clock-chooser.json) · [Swap return](examples/swap-return-function.json) · [Idle return](examples/idle-return-function.json)

```sh
sources=calculus/examples
python3 -m calculus.script "$sources/historical-conversion.json" --fuel 3 > swap.json
python3 -m calculus.script "$sources/historical-conversion.json" --fuel 2 > idle.json
python3 -m calculus.conversion_functions form "$sources/clock-chooser.json" > curried.json
python3 -m calculus.conversion_functions form "$sources/swap-return-function.json" --capture swap.json 0 > saved.json
python3 -m calculus.conversion_functions apply curried.json saved.json --backend native --fuel 8 > choose.json
python3 -m calculus.conversion_functions form "$sources/idle-return-function.json" --capture idle.json 0 > argument.json
python3 -m calculus.conversion_functions inspect choose.json
python3 -m calculus.conversion_functions apply choose.json argument.json --backend native --fuel 8 > application.json
python3 -c 'import json,sys; print(json.dumps(json.load(sys.stdin)["facts"]))' < "$sources/historical-conversion.json" > current.json
python3 -m calculus.conversion_functions run application.json --live idle.json --facts current.json
python3 -m calculus.conversion_functions run application.json --live swap.json --facts current.json
```

`form` numbers its captured frames in command-line order. Depth zero selects the checkpoint’s most recent frame. `inspect` recovers the body and lexical environment from the saved word list. Both `run` commands use the same application file. Changing only the live history changes the selected reply from 21 to 30.

On supported macOS and Linux hosts, `apply` sends the two package word lists to the standalone CakeML function worker. The two application files and all three journaled application receipts record `application_backend`. The example checks that the author’s partial application and both receivers’ applications used `native`. `--fuel` bounds the depth of application. `--backend native` requires the worker and `--backend reference` runs the Python evaluator. `run --budget` separately limits the receiving vat’s effect attempts.

Use `--publish DIRECTORY` to stop after both applications have received a decision. Run `--restore DIRECTORY` to restore the warrant and settle the paused receiver with its own journal. Use `start-function` to form a value, `carry_function` to transfer it and `apply-function` to create a new value. Then `instantiate-function` links a script value to a pinned live history for `run-script`.

## Synthesize a policy from what the resident can observe

```sh
python3 -m calculus.check calculus/examples/contact-policy.json
```

Two crews share observation 0 when they must decide. In the first possible world, transmitting immediately on channel 1 succeeds. In the second, immediate success requires channel 2. The crew can also choose action 0 to wait for a signal. After waiting, observation 1 calls for action 10 and observation 2 calls for action 11. The example returns a single policy containing all three assignments, including the common decision to wait. Change the second signal's `"at": 2` to `"at": 1` to make those signals indistinguishable. Now the worker reports `impossible`, even though a controller told which world it occupies could win each world separately.

A `solve-policy` judgment takes one `scenario` field. Its finite tree uses these constructors.

| Scenario | When a uniform policy satisfies it |
| --- | --- |
| `true`, `false` | The terminal outcome wins or loses. |
| `{"choose":{"at":k,"options":[[a,t],…]}}` | At observation `k` the policy chooses a listed action `a` and satisfies that action's continuation `t`. Actions in one menu must be distinct. An empty menu loses. |
| `{"all":[t,u]}` | The same policy satisfies both scenarios. Use this for an opponent's legal replies, or a choice of hidden initial worlds. |
| `{"any":[t,u]}` | The policy satisfies at least one of the two conditions. A resident choice that must be consistent across histories belongs in a `choose` menu. |
| `{"guard":[k,a,t]}` | The policy assigns action `a` to observation `k` and satisfies `t`. A nonempty menu elaborates to a disjunction of these guards. |

Observation and action names are natural numbers. The author assigns the same observation name whenever the acting resident has the same information *at the time of that decision*. A name may represent an entire visible prefix. Giving hidden histories different names gives the controller access to that distinction. To model several actors, assign names according to each actor's own view and give distinct actors separate name ranges unless they must share a decision.

Supply an optional `"commitments": [[observation,action],…]` to synthesize under previously fixed decisions. Each observation may appear once. Channel 1 at observation 0 wins in the first world alone. Add the second possible world from the example while holding `"commitments": [[0,1]]` fixed. The worker reports `impossible`: no winning policy can preserve the decision to transmit on channel 1. Allowing a replacement policy recovers the decision to wait. The returned table preserves every committed observation and action. To see which decisions a repair adds, compare the two tables by observation name. Their entry order carries no meaning.

A winning response contains a partial table `[[observation,action],…]`. Every total policy extending that table wins. An empty winning table means every policy wins. The kernel returns `impossible` exactly when no policy satisfies this finite scenario, including its constraints on repeated observations. The unselected alternatives of a successful menu impose no further decisions. The source command exits with status 0 for a policy, 1 for impossibility and 2 for an input or backend error. The usual `--backend hol` runs the same packet in HOL4. [Uniform policy semantics](../hol/uniformStrategyScript.sml) · [Search with fixed decisions](../hol/strategySearchScript.sml) · [CakeML execution guarantees](../cake/strategyExecutionScript.sml)

Use `admit-policy` to check whether **every** way to complete a particular table wins. Give it the same scenario and a required `commitments` list. A `certified` response means the table suffices as written. A `counterexample` supplies a concrete losing policy. Use all submitted assignments and map each remaining observation to the returned `default_action`. The judgment exits with status 1 in this case.

For the example, `[[0,0]]` leaves both signal responses open. `solve-policy` finds a winning extension. `admit-policy` returns `default_action: 12`. Waiting at 0 and choosing 12 at either subsequent signal loses. Supply `[[0,0],[1,10],[2,11]]` and admission succeeds. The kernel can test universal admission finitely because the scenario uses only positive guards on finitely many named actions. A fresh default action makes all guards on undecided observations fail. Any winning branch there remains winning when those observations acquire other actions. [Admission judgment](../cake/strategyExecutionScript.sml)

## Edit and resume a carried program

```sh
python3 -m calculus.check calculus/examples/resume-capsule.json
```

The archive in this example has consumed one observation. Key 10 returned 7 at a swap. Its program next asks for key 20. The original would return the next reply plus the clock code. The revision adds a branch for reply 41 that proposes a write under grant 5. At the supplied cut, key 20 returns 41 at an idle, producing the word `[swap,idle]` and code 5. The revision therefore proposes writing 146 (`100 + 41 + 5`). The standalone judgment evaluates authorization. A journaled vat commits the effect on an explicit execution turn.

The `program` and optional `revised` fields are finite instruction tables. The shared `entry` defaults to 0. Program counters are zero-based. Each `ask` has a key, a list of `[reply, pc]` cases and a fallback `default` counter. Distinct reply cases may jump backward or form cycles. A `return` computes `bias + reply × lastReply + clock × clockCode`. A `write` has those coefficients and a required grant. The initial reply is 0 and an empty clock has code 1. The first bit of a chronological tape is its least significant event bit beneath the leading 1.

A prefix records `[key, reply, clockBit]` triples in consumption order. The current `facts` table supplies one row per available key. Both programs must ask each archived key on the path reached by the actual replies. The programs may use different counter numbers and may change any future reply branch. Each recorded payload and clock bit must still agree with the receiving cut. On success, only newly consumed observations count against `budget`. A terminal instruction and its grant check are visible even when the budget is zero. [Machine and replay judgment](../hol/openImageScript.sml)

| Kernel status | Meaning |
| --- | --- |
| `value`, `wrote` | The new program returns a value, or computes a write allowed by this cut. |
| `denied` | The new program reached the reported write with its grant absent from the current cut. |
| `parked`, `yield` | The next read lacks a current observation, or an available observation waits for more budget. |
| `edit`, `stale` | Old or revised control fails to ask the recorded key, or the current cut fails to reproduce its payload and clock. The zero-based offset and returned prefix locate the first discrepancy. |
| `bad` | The program tables, entry, or unique-key requirement on the cut failed validation. |

Changing the future idle to a swap makes the revised write 148. Making the same change *after both replies have been archived* gives `stale` at offset 1 and retains the first observation. Removing grant 5 keeps the full two-row prefix and gives `denied`. These distinctions let a recipient choose whether to supply evidence, give the current program more time, or fork an earlier prefix with a new continuation. [Source example](examples/resume-capsule.json)

An optional `charts` list relates the program’s observations to physical facts at the recipient. Names run forward through the list and reply/clock pairs run backward. For example, with `"charts":[{"names":[[10,110]],"read":[[10,[[70,0,7,1]]]]}]`, physical key 110 returning 70 at an idle realizes the archived observation that key 10 returned 7 at a swap. A missing table uses the identity observation. An explicit empty reply table hides that entire fiber. A charted result contains the native program’s `prefix` and a `raw_prefix` giving the physical row that realized each retained observation. The Python frontend materializes the finite visible cut. The worker receives that cut and the serialized capsule, and performs the replay, edit and grant checks. Run `python3 -m calculus.check calculus/examples/charted-capsule.json` for two composed charts that recover the same write of 146 from physical observations at keys 110 and 120. [Chart composition and finite observations](../hol/openClockViewScript.sml) · [Two-chart source](examples/charted-capsule.json)

### Implement a request with a resident method

```sh
python3 -m calculus.check calculus/examples/resident-methods.json
```

In this example the host asks request 10. Its method asks 20 and examines the answer. A 7 continues inside the method and asks 30. A 2 immediately dispatches tag 8 to the caller. A second layer implements 20 by asking 120, and implements 30 by asking 130 followed by 131 when 130 returns 9. The example has already consumed the answer to 120. Resuming consumes the two remaining observations and reaches the caller’s write under grant 9. The full clock word is swap, idle, swap (code 13). The last answer is 5, so the write is 118. [Complete source](examples/resident-methods.json)

Either `program` or `revised` can wrap a host table as `{"host": …, "width": 2, "methods": […]}`. Each method has a unique numeric `name` and a nonempty `body` of at most `width` slots. A body starts at slot 0. Two instructions suffice.

| Method instruction | What happens when the recipient supplies an answer |
| --- | --- |
| `{"probe":{"key":20,"cases":[[7,{"local":1}]],"default":{"reply":8}}}` | Ask 20. On 7, continue at slot 1 of this invocation. For any other answer, dispatch tag 8 through the original host request’s cases and fallback. |
| `{"tail":30}` | Ask 30 and dispatch its answer unchanged through the host request. |

Local branches can cycle. Missing evidence parks at the actual outstanding key, and each observation consumes one unit of budget. Tagged dispatch determines where the caller continues. The observed answer and clock bit enter the tape, including when the dispatch tag differs from the answer. In the example, a 2 at 120 dispatches tag 8 while the caller still reads 2 as its last answer. The host and each successive wrapper can be authored independently. A wrapper rewrites the requests exposed by its host, so another wrapper can implement the first method’s own requests.

`entry` names an instruction in the innermost host. The compiler reserves one block per host instruction at each layer. Original and revised programs share the larger declared width at corresponding layers, counting from the host outwards. An absent layer forwards its host’s requests. Reported counters address the resulting ordinary instruction table. In the example, the host write at 2 becomes counter 12 with widths 3 and 2. Finite observation charts can then rename or reinterpret the emitted method keys. The logical and physical tapes remain available through `prefix` and `raw_prefix`. [HOL4 method compiler](../hol/openMethodScript.sml)
