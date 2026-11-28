# Resident calculus

The source term `let #0 in seal(101, #2, #0)` can travel with its open context. In `quote-ground.json`, the context supplies a question `q` and a proof of `Ground(101, q)`. The let introduces one more binder. The question moves to index 2 inside the body, while the newly bound proof is at index 0.

```sh
python3 -m calculus.check calculus/examples/quote-ground.json > /tmp/ground-quote.json
python3 -m calculus.check calculus/examples/install-ground.json --quote /tmp/ground-quote.json
python3 -m calculus.check calculus/examples/convert-ground.json
```

`quote` checks and emits an open term with its telescope and declared result type. `instantiate` checks that package again using the caller's evidence, checks every supplied argument in dependency order, and checks the substituted result type. Substitution under let lifts open arguments. `run` accepts the same data with a closed destination and returns the evaluated natural number. The `check` judgment compares type syntax exactly. `check-convert` allows the index conversion formalized in `residentConvertedTyping`. The example checks a proof of `Ground(101, 13)` at `Ground(101, 6 + 7)`.

Each context and argument list is newest first. A variable in a context entry refers to that entry's older tail. The declared result and the term refer to the whole context. A let body's variable 0 refers to the let-bound value. A type is `"Nat"` or `{"ground": [root, statement]}` with two natural-valued terms. Terms are single-key objects with `var`, `lit`, `add`, `let`, `known`, or `seal`. A `known` literal cites three naturals, the root, statement and proof. A `seal` checks the indices on an existing evidence term.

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
