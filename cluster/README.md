# Moving a live vat

From the project root, `python3 cluster/host.py` runs a coordinator on stdin/stdout. Its two local members are `west` and `east`. Each owns a separate process and heap for each vat it hosts. `VAT_KERNEL` selects the same ML executable as the standalone runtime. After building the kernel, run `python3 -B cluster/test_cluster.py` for the two-member handoff and concurrent resumption test.

Send one JSON object per line. Replies have `ok` and either `value` or `error`. Start a suspended image on `west`.

```json
{"op":"spawn","member":"west","code":["tip","home","flip","tip","if-arrival"],"slot":"lhs"}
```

Substitute the returned `vat:…` string for `REF` below. The `send` operation forwards an ordinary [vat runtime](../runtime/vat.py) turn. The receipt issued on `west` works on `east`.

```json
{"op":"send","vat":"REF","turn":{"op":"step","event":"grow"}}
{"op":"send","vat":"REF","turn":{"op":"issue","target":"arrival"}}
{"op":"move","vat":"REF","member":"east","if_generation":0}
{"op":"send","vat":"REF","turn":{"op":"resume","receipt":[2,9,2]}}
{"op":"where","vat":"REF"}
```

The program returns the opposite departure port when the tip is `arrival`. The last two replies return `old-rhs` and `{"member":"east","generation":1}`. `fork` takes the same `vat` and `member` fields as `move` and returns a new reference at generation zero. Forking a pending vat gives each branch an independent opportunity to settle. Moving it preserves the single opportunity. Supplying `if_generation` on a request rejects a stale observation of ownership before the worker receives the turn.

For configured members, pass a JSON file to `python3 cluster/host.py members.json`. Each `argv` must launch a fresh worker speaking the vat protocol over stdin/stdout. An optional `cwd` sets the launcher's working directory. For example, a fixed deployment with the runtime and kernel installed at each site can use these member entries.

```json
{
  "west": {"argv": ["python3", "/opt/vat/runtime/vat.py"]},
  "east": {"argv": ["ssh", "-T", "east.example", "python3", "/opt/vat/runtime/vat.py"]}
}
```

Run `VAT_TEST_MEMBERS=members.json python3 -B cluster/test_cluster.py` to exercise the same handoff, fork and admission tests on configured `west` and `east` workers.

To put just `east` in a local Linux container, set `VAT_TEST_DOCKER_IMAGE` to an installed image containing Python 3.10+ and `cc`. For example, run `VAT_TEST_DOCKER_IMAGE=ghcr.io/astral-sh/uv:python3.12-bookworm python3 -B cluster/test_cluster.py`. Each worker gets its own temporary build directory. The test disables network access and image pulls, and mounts the runtime and generated kernel files read-only.

The coordinator serializes calls to each reference, including snapshots and migrations. Threads using `Cluster.turn` can run independent vats concurrently. The JSON-lines CLI serves one request at a time. The source remains authoritative until the destination validates its image and acknowledges installation. The coordinator then swaps the route, increments its generation and closes the old worker. Only the coordinator holds the worker pipes. Member disks can be independent because only the image bytes travel through the coordinator.

This prototype keeps routes and active images in memory. References last for the coordinator session. A failed destination install leaves the existing route usable. A lost reply from an active worker makes that vat unavailable with an unknown turn outcome. The coordinator never automatically replays that turn. A stalled worker can block its vat. The trust model assumes a single coordinator and cooperative members.

## Supply a missing callback to a journaled resident

The resident mesh gives each member a stable world number and a SQLite journal. To run a two-vat capture and resume it after both workers exit, use the [growing request example](../calculus/README.md#resume-a-request-whose-fiber-has-grown). For an existing deployment, `python3 -m runtime.mesh members.json` accepts JSON lines. Its members file maps decimal world IDs to `argv` and optional `cwd`. Each command launches `runtime/vat.py --world N --store FILE` at that member. The owner and donor can keep their journals on different disks.

Use `Mesh.invoke(world, request)` for member turns, or wrap the same request in `{"op":"invoke","world":N,"request":…}` on the router.

| Member turn | Fields | Effect |
| --- | --- | --- |
| `growth-cut` | No other fields for the current cut, `version` for a recorded cut, or `version` and `facts` to replace. | Reads the owner’s admitted fact table or records a new version at the expected cut. |
| `publish-callbacks` | `root`, `callbacks` | Publishes case IDs, open terms and clock words at an immutable donor root. |
| `archive-growth` | `branch`, `request`, optional `providers` | Archives a growing request with its schedule and optional case selection. Omit inline facts and start with empty donors. Each provider has a fresh `case`, a remote `world` and a publication `root`. |
| `route-callback` | `branch`, `provider` | Pins a location for an unrouted fresh case. Unrelated cases may stay unrouted. |
| `fork` | `branch`, `child`, optional `select` or `replace-callback` | Carries archived source and collected bodies to another branch. The child makes its own requests and checks its return at its current cut. |
| `inspect` | `branch` | Reads the archive, pending question, completed value and branch events. |

A router turn `{"op":"advance","world":1,"branch":20}` runs the owner and handles one callback exchange if needed. To separate production from acceptance, use `{"op":"send-callback","world":1,"branch":20}`, save the returned ticket, and later use `{"op":"receive-callback","ticket":…}`. The ticket addresses the producer's recorded offer by caller, branch, slot and donor world. The full question also binds the fresh case, publication root and a digest of the archived program. The owner checks that exact question, validates the callback using the current cut, and records the delivery in one transaction. Redelivery reproduces the first delivery outcome. If that outcome was a refusal due to a revoked fact, a fresh `advance` can execute the retained callback after the owner restores the fact. [Member implementation](../runtime/growing_requests.py) · [Mesh router](../runtime/mesh.py)

If a delivered program fails an open equation at a seam, its immutable publication can be replaced on a fork. For a conflict ending at fresh case 7, invoke `{"op":"fork","branch":20,"child":21,"replace-callback":{"case":7,"world":2,"root":45}}` at the owner. It rechecks the parent's conflict at the current cut, carries the parent's selection, schedule and other callbacks to the child, and opens case 7 there with the new pinned source. Advancing branch 21 asks the provider for the replacement and checks its incident seams and tickets again at delivery. A second incompatible publication can produce another conflict. Branch 20 keeps the original body and delivery outcome. This repair applies to a callback received from a provider. An `inherit` equation is an explicit part of the source archive.

## Carry an editable program between vats

```sh
python3 examples/capsule_handoff.py --capture /tmp/liml-capsule
python3 examples/capsule_handoff.py --resume /tmp/liml-capsule
```

Use a fresh directory for capture. The first process publishes addressed observations, parks an owner program after its first external reply, and carries the program and consumed prefix to a second vat. That vat forks the image, installs new control for a future reply, and sends the revision back before either program takes that future branch. The second command opens only the receiving owner. Its journal retains the observations and issuer identities needed to continue offline.

| Turn | Fields | Result |
| --- | --- | --- |
| `publish-capsule-replies` | `root`, `facts` | Publishes immutable physical `[key, reply, clockBit]` observations at the issuer. |
| `capsule-cut` | `version`, `facts`, `grants`, optional `pins` and `charts` | Updates the receiving cut at its expected version. A pin binds a physical key to one issuer world and immutable root. A read-only turn retrieves the current cut or a named version. |
| `start-capsule` | `branch`, `program`, optional `entry` | Checks the finite instruction table at budget zero. |
| `carry-capsule` (router) | `world`, `branch`, `root`, `target`, `child`, optional `program` | Seals a publication in the source vat and installs it in the recipient. The recipient checks how much of its prefix can run at the receiving cut. |
| `fork` | `branch`, `child`, optional `program`, `keep` | Creates an independent branch after both versions replay the retained prefix. `keep` counts chronological observations. |
| `advance` (router) | `world`, `branch`, optional `budget` | Executes the branch at the current cut and services a parked, pinned remote read when budget permits. The default budget is one fresh observation. |
| `capsule-origin` | `branch` | Retrieves the immutable incoming envelope, including its program, consumed tape, physical observations and issued offers. |

For separated issuance and delivery, use `send-capsule-query` with the owner’s `world` and `branch`. Later call `receive-capsule-query` with its `ticket`. A pending slot is bound to the target issuer and root, caller, branch, program and consumed prefix. Acceptance checks the current pin again. The owner journals the first delivery result and replays that result if the same ticket arrives twice. An obsolete delivery can be recorded as `displaced`.

Admission during installation or forking only inspects the native verdict. An explicit execution turn that reaches an authorized write creates a branch-local object at its grant key in the same SQLite transaction as completion. Redelivery and a repeated execution turn leave the object at version 1. Each fork owns an independent output. This protocol assumes trusted member processes and a finite receiving cut. [Capsule source and status vocabulary](../calculus/README.md#edit-and-resume-a-carried-program) · [Durable custodian](../runtime/capsule_store.py)

## Carry a conversion and deliver its actual reply

```sh
python3 examples/halfway_conversion.py --capture /tmp/liml-flight
python3 examples/halfway_conversion.py --resume /tmp/liml-flight
```

Use a fresh directory for capture. The origin seals two key programs after they agree on their first affine coordinate. Two receiving branches install the same image and grow it by the same new case. Each donor runs the same query program and chooses from the same table of open terms. One reads swap followed by idle, the other reads idle followed by swap. These runs return 5 and 6. Their results select different callbacks, and their observed words become the callback clocks. Each recipient issues an address containing the converted key, both ports, clock code and both warrant values. A reply provider can distinguish calls that reach the same port. The first process obtains both actual replies and delivers them after the destination warrant has been revoked. The second opens the receiver alone, readmits the missing fact and settles each parked branch.

| Turn | Fields | Result |
| --- | --- | --- |
| `start-conversion` | `branch`, `count`, `request` | Captures a prefix of the open key comparison using the source vat’s current growth cut. Supply a grow-request without inline facts. |
| `carry-conversion` (router) | `world`, `branch`, `root`, `target`, `child`, optionally `select`, `extension`, `providers`, `reply_provider` | Installs the origin's immutable frame. The receiving extension may declare new case IDs and seams. A provider pins a case to a world and callback publication root. The reply provider pins a world and reply publication root. |
| `publish-run-callback` | `branch`, `root`, `case`, `arms` | Publishes the callback induced by a completed query resident. Each arm contains a natural terminal `value` and an open `term`. The donor’s chronological marks supply the word. |
| `publish-conversion-replies` | `root`, `replies` | Publishes rows of the form `{"offer":[key,sourcePort,destPort,clockCode,sourceWarrant,destWarrant],"reply":actual}`. Each row names the full offer. |
| `send-conversion-reply`, `receive-conversion-reply` (router) | `world` and `branch` to send, saved `ticket` to receive | Obtains the provider's pinned answer, then presents it to the issued frame in a later owner transaction. |
| `advance` (router) | `world`, `branch` | Advances a resident with its current facts. A successful typed return is recorded once for that branch. |

A static publication uses `publish-callbacks`. A run-selected publication carries the donor program, logical and physical observations, chart, terminal result, historical origin and pinned observations. The receiving vat checks carried observation receipts against known pins and its own issuance journal, then replays the donor program with zero new observations and selects the named arm again. Historical receipts stay outside the receiving fact cut. Each observed mark occupies a singleton scheduling block, preserving its position even when the receiving archive uses the exchange schedule. A historical write verdict can be replayed without executing another write. Both publication forms use the same `send-callback` / `receive-callback` turns. The receiving vat still checks the typed callback and its seam against the conversion frame. In the example, the two native offers have clock codes 5 and 6. Their replies are 201 and 203. Pulling them back gives 200 and 202. The donor programs return 15 and 26. Both return attempts are missing exactly `[1,13,101]` at the revoked cut. A replay of an already delivered ticket retrieves that original decision, while a new execution turn uses the repaired cut and retained answer. The resulting effect is the resident’s durable typed return. [Native source notation](../calculus/README.md#carry-a-suspended-conversion-to-another-cut) · [Complete exchange](../examples/halfway_conversion.py) · [HOL4 replay, seam and return theorems](../attic/hol/runCallbackScript.sml)

## Carry a partially received typed reply

```sh
python3 examples/field_handoff.py --capture /tmp/liml-typed-reply
python3 examples/field_handoff.py --resume /tmp/liml-typed-reply
```

Start with a fresh directory. A conversion returns 13 from its callback, with clock code 3 and an actual reply of 203 from its pinned issuer. A separate resident queries a pinned sensor and receives 47. The field custodian takes that result directly from the completed resident. The original callback provides root 13, and the new reading plus the original clock code provides statement 50. The next field therefore asks for a witness at `Ground(13,50)`. The sender seals the resulting checkpoint and sends it to a second vat. The second command uses only the receiving journal. It asks for the missing ground triple, adds that triple to the current cut, and retries the same field revision. The terminal result is witness 88 at the address computed from the sensor reading and the original conversion. [Two-vat field program](../examples/field_handoff.py)

| Operation | Fields | Meaning |
| --- | --- | --- |
| `start-fields` | `branch`, `conversion`, `schema` | Starts from an actual completed local conversion. The new branch retains its issued frame, pinned answer and receipt. |
| `supply-field` | `branch`, `revision`, either `value` or `from_capsule` | Supplies an explicit word or reads the result of a completed local query resident. The worker checks historical fields and the new word at this cut before advancing the revision. |
| `carry-fields` (router) | `world`, `branch`, `root`, `target`, `child` | Seals an open checkpoint and verifies it against its issuing history, then checks the prefix at the receiving cut. The installation reports both the origin and the local decision. |
| `advance` (router) | `world`, `branch` | Reopens the branch without adding an input and reports its current closed field address, missing evidence or completed result. |

A field obtained through `from_capsule` carries its producing program, logical and physical observations, terminal result and pinned answer receipts. The recipient replays this history and checks the resulting value against the particular field position. A missing fact leaves the input revision open. The branch that accepted a field can replay the same submission at the same revision and retrieve its original decision. A new custodian starts at the revision following the carried prefix. A different value or producer at an already consumed local revision is rejected. A complete branch records one typed result. The archived historical cut lets a recipient check what was accepted before transfer; every new field and every previously consumed ground witness are admitted again under the recipient’s live facts. [Native field notation](../calculus/README.md#receive-typed-fields-after-a-reply) · [Journal and custody protocol](../runtime/field_store.py) · [Exact admission of a run-produced field](../attic/hol/observedFieldScript.sml)
