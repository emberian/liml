# Opening an unfinished resident

The machine should let another vat take control while a resident is still implementing a question. The donor can disappear after transfer. A receiving editor must be able to discover the current question, choose a replacement continuation there, and run it using the receiving vat's present evidence. The history that brought the editor to that point is part of what the image promises to preserve.

## An edit that can see the original run

Run the two commands below from the repository root. The handoff uses two vat processes and SQLite journals. The comparison runs pure transactions against the packaged CakeML worker.

```sh
make handoff
python3 -m calculus.compare_images calculus/examples/compare-images.json
```

The comparison uses two entries of one program. Both entries ask keys 10 and 20, in opposite orders. Both go on to return 7 at the same instruction. The editor sees only the current outcome. Its first action installs a follow-up question at that instruction. Its second action supplies the missing evidence. The edited resident now returns 10 from one archive and 9 from the other. The executable returns action indices `[0, 1]`. With depth 1 the two archives agree for every available edit. Set the view to `receipt` and the different archived clock orders are visible after the first action.

This comparison has a finite observation horizon and a supplied menu of actions. The editor can pick its next action using its prior observations and private state. If any such editor separates two images within the horizon, there is a sequence of actions that exposes different frames. The HOL4 search constructs a shortest one. The Python command uses breadth-first search, reuses an already visited pair of continuations, and calls the native worker for each transition. The native `wrote` result is an observable proposal inside these experiments. [Adaptive editor theorem](hol/imageEditorScript.sml) · [Shortest distinguishing observation](hol/imageEditorSearchScript.sml) · [Application to the worker semantics](hol/openImageEditorScript.sml) · [Exact clock experiment](hol/openImageViewportScript.sml)

## What reaches the receiving vat

The image contains ordinary instruction tables, an entry address, and an ordered prefix of addressed replies with their clock marks. To install an edit, the receiver walks the original and revised tables against that prefix. Both programs must ask each recorded question in order. They can send the same reply to different instruction addresses. Each receipt must also match the receiving cut. If either check fails, the worker reports the first failure and returns the prefix it did validate. The source vat's original archive remains addressable. [Loader and failure positions](hol/openImageReplayScript.sml) · [Wire semantics and malformed input](cake/capsuleExecutionScript.sml)

A named method implements a caller's question by running a private instruction table. It may ask several physical questions, return a logical reply tag to the caller, or delegate a final question and forward its reply. A method can itself have its requests implemented by another method. The bytecode compiler reserves space for the private program counters so an editor can reach a cut *inside* the method. The caller branches on the returned tag. The retained tape contains the actual physical replies and marks, including those issued by the inner method.

Run `python3 -m calculus.check calculus/examples/resident-methods.json` for a two-layer example. It reopens partway through the first method. The inner questions go to keys 120, 130 and 131. The last physical answer, 5, returns control to the caller's write branch. With the original marks and grant 9, the native worker proposes 118. [Compiler and source frame correspondence](hol/openMethodScript.sml) · [Nested method return](hol/openMethodRelayScript.sml) · [Authored program](calculus/examples/resident-methods.json)

This makes separate operations possible on the same image.

| Operation | What the receiver can establish |
| --- | --- |
| Open at an intermediate question | The ordered answers determine the reached instruction and its executable remainder. On an admitted packet, every run of the bounded Cubical intervention yields the packet's response words, and there is a run that realizes them. [Intervention adequacy](cubical/OpenImagePacket.agda) |
| Add a newly available answer | The parked key can be filled using the new reply and its clock mark. Control takes the branch for that reply, giving the new continuation the entire preceding journal. [Growth at a parked request](hol/openImageExecutionScript.sml) |
| Graft a donated continuation | The actual bytecode runs the original resident up to the first selected reply it consumes. At that point the donor takes over with the same history and the remaining budget. This includes cuts inside cycles. [First live crossing](hol/openImageGraftScript.sml) |
| Change clocks twice | Composing finite charts gives the same worker words as materializing the intermediate cut and replaying there. When several local readings use one physical key, one physical value and clock mark must serve them all. [Clock descent](hol/openClockDescentScript.sml) · [Translated composition](cake/openClockExecutionScript.sml) |
| Reconstruct a resident from captures | The observed reply histories determine a single control table exactly when identical histories prescribe the same next question. A single receiving cut additionally requires consistent answers and marks for repeated keys. The algorithm produces code and facts, or the conflicting observations. Its input describes unfinished questions. Unobserved branches receive a stop. [Constructive reconstruction](hol/openImageReconstructionScript.sml) |

There is also a converse to clock transport. Fix the grants and compare two charted receiving cuts. Every well-formed capsule has the same outcome for both exactly when every logical key offers the same reply and clock mark, or is absent in both. If they disagree, a resident that asks that one question and encodes the answer and its mark in its return value distinguishes the cuts. This applies even to an editor that cannot inspect the journal directly. A larger physical fiber can remain invisible when both charts present the same answers to the resident. [Exact observable clock equivalence](hol/openClockSeparationScript.sml) · [Native boundary](cake/openClockExecutionScript.sml)

In the two-vat handoff, the visitor runs the original program and gets 46. A fork installs a write as the continuation of the new reply and proposes 146. After carrying that program home, the same continuation sees a different clock. The home vat records a denial. It can later reconstruct its historical observation using a chart, recover the required grant, and settle 148 locally with the visitor offline. Restarting and replaying the request returns the same receipt for that write. The host uses a local SQLite transaction. [Handoff program](examples/capsule_handoff.py) · [Custody and evidence](cluster/README.md)

Independent local writes raise a further question. Two vats can replay the same history and cite the same grant while proposing different amounts. The checked joint admission operation requires their exposed statements to agree on the information the joint operation needs. For equality of *n* distinct turn identities, even nondeterministic local proof checkers need at least *n* different shared labels. This bound concerns the identity of a claim, regardless of the size of its proof. [Joint claims and their information bound](hol/openAuthorityProjectionScript.sml) · [Application to actual capsule outcomes](hol/openAuthorityImageScript.sml)

## Foundation and next phases

HOL4 proves properties of the executable loader and connects the CakeML worker's returned words to those semantics. Safe Cubical Agda separately interprets the same concrete word grammar as a resident whose continuations can be opened at reachable cuts. The two provers have their own definitions of these words and their meanings. The general method-compiler proof starts from method tables in HOL. Python parses the JSON notation and constructs the native tables. For the nested program, all 24 emitted instructions matched HOL’s compiler. A general verification of the JSON front end remains open. The deployed host is a cooperating cluster with journaled custody. [Higher transfer criterion](TRANSFER.md) · [Cubical wire format](cubical/OpenImageWire.agda) · [Translated worker](cake/capsuleExecutionScript.sml)

Three larger obligations remain for the intended semantic computer.

1. *Dependent instructions.* The current wire replies are natural numbers paired with a clock bit. General source requests can have a changing key, a transported warrant and a reply type that occurs in the continuation. A richer compiler needs a representation for that whole context and an adequacy theorem for editing **inside** its transport. [Source request equality](cubical/SourceEquations.agda)
2. *Open-ended execution.* Finite instruction graphs can contain cycles. Today's portable execution and editor comparison have explicit horizons. The productive clock semantics already describes infinite futures. A persistent vat scheduler would need to connect native chains of finite captures to those productive sessions and state its fairness assumptions. [Productive clocks](cubical/ProductiveRefoliation.agda)
3. *Common enactment.* A successful vote or grant separately checked at two live images can refer to two different turns. A distributed commit primitive must bind both effects to the same exposed claim and recover from interrupted settlement. The local once-only write and the joint admission theorem supply two of its obligations. [Scope of the joint operation](hol/openAuthorityImageScript.sml)
