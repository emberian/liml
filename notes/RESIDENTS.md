# Resident programs and their evidence

In *Implementing the semantic computer*, Lab already returns an answer and a receipt to the host. Its example resident sees only the answer. The release criterion asks for the missing operation. Town must inspect the grounds of a particular answer, use them in its next operation, reject the same answer to another question, and explain the eventual edit after Town and Lab independently restart.

*A civilization of executable views* asks a further question. If the original author observed range, can the recipient replace that observation with a question about a different crew’s offer? The replacement can introduce another participant, another refusal, and another period of waiting. These two requirements motivate the durable reader and the operation for replacing a read by an authored protocol.

## Run a custodian

`python3 runtime/vat.py --store town.sqlite --world 10` opens a SQLite store bound to world 10. It speaks one JSON request and reply per line. `python3 runtime/mesh.py members.json` starts the trusted router. A member configuration maps world IDs to process launch commands. Give each world a separate database.

```json
{
  "10": {"argv": ["python3", "runtime/vat.py", "--store", "town.sqlite", "--world", "10"]},
  "20": {"argv": ["python3", "runtime/vat.py", "--store", "lab.sqlite", "--world", "20"]}
}
```

Send `{"op":"invoke","world":20,"request":{"op":"publish","root":7,"entries":[[3,13,41]]}}` to seal a finite table at Lab. It maps method 3, argument 13 to answer 41. A second different publication at that root fails. The `start` request installs source at a branch. Each `advance` takes one resident step, dispatching an ask to the member designated by the program.

An addressed question encodes the caller, branch, slot, producer world, pinned root, method and argument as seven naturals in that order. An admitted statement adds its answer. All later computations can project any field of any earlier answer. The current reply family is natural-valued, indexed by the full question. The checker enforces lexical row scope and expression shape. An open parameter can hold another expression. The finite expression language supports field projections, natural constants, addition, equality and strict conditional selection.

| Source operation | What happens |
|---|---|
| `ask` | Evaluate the world, root, method and argument expressions. Journal the pending slot before dispatch. The callee records a stable answer for the intent. The caller checks the addressed statement, binds it as a new row, and advances once. |
| `put` | Evaluate a branch-local key, expected version and value. Check the version and commit the edit, its citations and the new program counter in one local transaction. A conflict preserves the row evidence and records the failed precondition. |
| `emit` | Return executable source as the program’s terminal result. Bind selected template parameters to expressions evaluated in the issuer’s current environment. The template has its own row scope and can retain parameters for its recipient. The issuer journals the grounds. A recipient can plant the returned form with its own empty statement environment. |
| `stage` | Capture the causal view for a proposed guarded edit, the write grant and the target version. Preserve this historical claim alongside the evolving current claim. |
| `refoliate` | Evaluate a rank expression on each event using earlier answers and the event itself. Change an authorized proposal’s current clock, including while its ordinary continuation is waiting. |
| `await-common` | Open a guarded hole on a staged view, addressed to a provider and immutable inventory root. Bind one checked witness for all visible cases with the anchor's rank. Later uses can trigger a new request when the view changes. |
| `regraft` | At the owner, check the live grant, target version and evidence for the current view together. A successful write includes the claim it discharged and the statements it used. |

A read whose argument depends on another statement records that dependency in its journal. A write or emission explicitly cites at least the rows its operands inspect. The router obtains answers from configured producers. The local journal interface and its producer channels are privileged. Any cooperating custodian can corroborate its own historical answer with `explain`. This profile assumes trusted custody, local transaction isolation and durable storage.

## What the recipient receives

*Fork* copies a local branch’s checkpoint and objects. Copied rows keep their historical origins. An unanswered question receives the child’s branch identity before dispatch. Each branch can fill its own open parameters. Filling a spent or outstanding instruction must preserve the already issued source.

*Quote* lets the holder name exact subexpressions to abstract, even on a completed program. *Refine* replaces one addressed read with a nonempty sequence of new addressed reads. The last statement binds the original variable in the suffix. All later field projections and citations are reindexed. If the replacement answers under a different issuer or slot, code that reads those fields can observe the change. *Plant* starts the resulting source at a fresh branch. A third world can run it after the publisher shuts down. These three operations are available through the custodian interface. Emission of a specialized form is also available inside authored source.

*Export a selected view* when the recipient should receive only particular readings. An archive first validates a settled address-machine image against the original kernel. `trace-slice` exports the selected cuts to canonical bytes. `publish-slice` lets a second world serve only those readings. In the detour example, selecting cuts 0, 1 and 4 produces identical bytes for the two private histories. Adding cut 2 distinguishes them. The full `publish-image` interface is for a custodian entitled to the entire trace. All cut readings together reveal the whole address trail.

A resident can also emit a binding policy for its portable reads. Each input can retain a historical citation, follow a durable channel or open as an addressed hole. A revised upstream answer can invalidate just the dependent part of a live view. The receiving fork can propose its result to the origin under the origin’s current write grant. [Live membranes and incremental readout](MEMBRANES.md)

## Mechanized and executable claims

| Claim | Evidence |
|---|---|
| Every closed source expression agrees with its compiled tape, including failed reads. Its syntactic field support determines which reads must be available. | [Source compiler and support proofs](../hol/residentSourceScript.sml) |
| Successful statement admission followed by expression evaluation agrees with interpreting the expression in the extended evidence environment. A changed question with the same answer fails admission. | [Wire correspondence](../cake/residentExecutionScript.sml) and [exact admission](../hol/residentExprScript.sml) |
| Inserting intermediate rows and reindexing the source preserves existing reads. Substituting a row with changed fields can distinguish observers. | [Protocol refinement](../attic/hol/residentRefineScript.sml) |
| Every original bytecode observer agrees on both recordings. The second cut distinguishes them. Restriction to selected cuts agrees precisely when each selected reading agrees. | [Trace view theory](../attic/hol/traceViewScript.sml) and [process and byte tests](../tests/test_trace_query.py) |
| New read protocols, reopened source forms and emitted instruments run on independent stores. Version conflicts, wrong-root answers, retries, duplicate delivery and abrupt process exit have executable controls. | [Refinement](../tests/test_refine.py), [forms](../tests/test_forms.py), [emission](../tests/test_emission.py), [resident processes](../tests/test_resident.py) and [transactions](../tests/test_resident_store.py) |

HOL4 and the CakeML translator cover expression evaluation, statement matching, clock and fiber selection, and the decision to grant a guarded write. A receiving vat can replay a peer's common-witness membership proof in Candle and consume the filling through the native evaluator. Python implements the JSON translations, routing, form manipulation and SQLite protocol. Their guarantees here come from tests. It would take a further proof to describe a whole persistent, effectful resident turn with the same assurance as the pure kernel. See [the clock and settlement contracts](FOLIATIONS.md), [guarded holes](WITNESSES.md) and [the Candle profiles](../../candle/README.md).

## Research gates

| Ambition in the design papers | A result that would change the implementation |
|---|---|
| Open dependent protocols and dynamic logic | Give an unanswered operation an indexed reply type, a choice owner and an explicit residual program. Prove simulation for a whole authored turn, including its next question, citations and affine uses. Distinguish a choice fixed before hearing a signal from a strategy permitted to choose after hearing it. |
| Foliations and higher transport | Residents can express every causally closed cut of a finite clocked history. Strict calibration transports a cut or leaf and its demands. For independent exchanges of three events, compare the two induced transports on a suspended continuation, including what it can still ask and commit. |
| Culling, growth and regrafting | A guarded release now carries its historical evidence through a new platform’s birth and rechecks authority at regraft. A stronger case would transport a multi-step program with outstanding choices through a merge where formerly distinct observations become indistinguishable. The observer-section theorem supplies an explicit obstruction. |
| Distributed live-image ML | Capture a typed executable environment with heap aliasing, mailbox and outstanding replies, move it between independently owned stores, then resuspend from inside the running computation. Stable references exist today in the address machine. Durable query programs run in separate per-world stores. Moving an arbitrary resident heap and its live obligations remains open. |
| Interoperable proof objects | Let a third world import an existing foreign proof under its own law, inspect its precise statement and cite it in a subsequent decision. Test a true statement about the wrong committed root. Today's corroboration profile is a cooperating custodian. Rooted DB proofs, STARK verification and recursive aggregation require definitions of the statements and composition laws they will attest. |

The broader QIIT presentation, contextual modal dependent core and dynamic HoTT described in *A foundation for dynamic HoTT* supply obligations for these layers. They become machine features when a constructor, interpreter and adequacy theorem agree on an example that a weaker foundation cannot express.

## Introducing an operation inside a running program

Can a resident teach a peer a question that the peer's boot language never named? The existing socket accepts a running implementation of a known public contract. The proposed language form introduces a fresh operation into a lexical scope. Its definition supplies the family of permitted arguments and replies, the next cut selected by each reply, and the resident code that implements a demand. A client compiled against the interface can receive the operation as a value. Its private implementation can suspend to ask another vat for evidence. Forking or exporting the value must say which receiving grants authorize a future use. [Existing socket contract](RESIDENT-INSTALLATION.md) · [Dependent source operations](../cubical/ResidentProtocol.agda)

A useful first client asks whether it may settle a rendezvous at this cut. The operation's author can supply a definition after the client has been compiled. Give a conventional migrating heap and the scoped version identical evidence about every past turn. Take their author offline. The receiver introduces a new arrival case and withdraws one write grant. Compare which question each client now asks, whether it can inspect and fill the outstanding obligation, and what happens at the attempted write. If a general heap interpreter can run the same definition with the same observable behavior, it is a candidate implementation of the language. Lexical confinement of the new name, independent linking and rechecking local authority are properties that can still distinguish implementations.

The representation theorem characterizes handlers using return and the two bind laws quantified over continuations. Running three sample calls supplies no such law. Method syntax interpreted by the kernel is one way to obtain these laws by construction. A broader proof-carrying introduction form would also need a checker for the precise law and its interpretation at the receiving cut. A meaningful adequacy theorem compares the *whole interaction*, including suspension inside the handler and what a separately linked continuation does after the result. [Handler representation](../cubical/HandlerRepresentation.agda) · [Authored method and decoder](../cubical/AuthoredHandler.agda) · [Recovering an interrupted interaction](../cubical/InteractionHandler.agda)
