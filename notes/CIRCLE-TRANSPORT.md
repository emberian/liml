# A circle action inside a living screenshot

A screenshot can suspend a signed itinerary after any turn, cross to a ticket family with the opposite clock action, and run its resident continuation against the receiving vat's evidence. The archived path includes future turns. A zero turn still records a cut at which a resident could ask a question.

Start at ticket 5 with the path `[2, -1]`. The old family adds each turn, giving the trace `[7, 6]`. The grown family subtracts each turn, giving `[3, 4]`. At the first cut the residues modulo four are both three. At the second cut the residues are two and zero. A frame claiming `[7, 4]` fails replay under the grown law even though its last ticket is correct. Reordering the old path gives `[4, 6]`, preserving the endpoint and changing what a suspended program saw.

Run the standalone example, or keep the checkpoint between processes.

```sh
python3 examples/circle_transport.py
python3 examples/circle_transport.py capture cut.json
python3 examples/circle_transport.py resume cut.json
echo '{"op":"apply","case":"grown","input":5,"path":[2,-1]}' | python3 -m calculus.circle_transport -
```

## Which observations travel?

Write $d$ for the winding of the consumed prefix. Starting at $z$, the two families reach $z+d$ and $z-d$. The receiving machine has three distinct choices.

| Choice | Exact condition or construction |
| --- | --- |
| Retain the same observation $P$ | Its value agrees on every starting ticket iff $2d$ is a period of $P$. For one direction of a Boolean warrant, forward closure suffices. For agreement at every winding, $P$ must factor through parity. |
| Transport the observation | The unique receiving observer that reproduces $P$ for every starting ticket at this prefix is $Q(y)=P(y+2d)$. These observers compose across clock changes and successive path segments. |
| Change the ticket coordinates | A chart commuting with every authored path in the same orientation has the form $f(z)=b+z$. Across opposite orientations it has the form $f(z)=b-z$. Specifying where zero goes fixes $b$. |

For example, a source callback tests “ticket equals one” after a positive turn from zero. In the receiving fiber the ticket is minus one. The transported question “ticket plus two equals one” returns the original answer. The native loss query checks unchanged exact or residue observations. The source form `circle-readback` executes the second choice for any receiving ticket. It asks the signed worker to validate the original cut, inverts the receiving prefix, applies that inverse to the supplied ticket, then runs the old prefix. An optional resident term evaluates on the two signed coordinates through the ordinary vat worker. The general $P$, $Q$, and chart results quantify over functions in the metatheory. [Observation transport](../hol/circleTransportObservationScript.sml) · [Chart classification](../hol/circleTransportChartScript.sml)

Run `python3 examples/circle_readback.py` to see the transported question. The frame starts from 19 and consumes `[3, -1]`. A resident reads the sign of a receiving ticket. For ticket 31 the restored old coordinate is 35 and both signs are positive. For ticket −2 the old coordinate is 2, so evaluating the sign in the two coordinate systems gives different answers. Reading back twice through opposite orientations returns precisely the starting ticket. Revoking the term’s required fact recomputes the numeric coordinate and refuses its typed observation. The audit records each worker request, reply and intermediate coordinate. [Authored readback](../calculus/circle_readback.py) · [Four native calls and uniqueness](../cake/circleTransportReadbackScript.sml)

For an exact ticket claim, agreement at a cut means $d=0$. For modulus $m>0$, agreement means $m$ divides $2d$. Every reported loss has a separating observation of the requested period. Querying several cuts inspects each prefix independently, in the original order, including repeats. The greatest common divisor of the doubled prefix windings determines the common periods required of an observer. [Executable criterion](../hol/circleTransportClaimScript.sml) · [Separating predicates](../hol/circleTransportClaimDescentScript.sml) · [Finite winding sets](../hol/circleTransportPeriodsScript.sml) · [Waypoints](../attic/hol/circleTransportItineraryScript.sml)

## Reopening a resident in another vat

```sh
python3 examples/circle_warrants.py
```

The origin publishes the entire path, seed, source law, consumed prefix, ordered claims and typed continuation under an immutable local root. A mesh member imports the publication under its own root. Repeated reads of the same cut and modulus use the slot of their first occurrence. They appear at each authored position in the continuation's telescope. A missing ground for repeated reads generates a single request.

The example captures `[3, -4, 1, 0]` after turn three, starting from one. It moves the publication from vat 7/root 91 to vat 8/root 53. The receiving process restarts with vat 7 offline. Its current facts under the old law include exact ticket four at cut one, encoded as eight. The grown law requires minus two there, encoded as three. Both have residue one modulo three. The receiver requests only `[53, 0, 3]` for the new exact observation. Once that fact is installed, its callback returns a checked witness of `Ground(53, 0)`. Removing `[53, 2, 1]` stops the callback on the next judgment, even though the two residues still agree.

The source and receiving evidence cuts can vary independently. The signed worker checks the trace against its declared path. Custody of the archived path comes from the trusted vat publication and mesh handoff. The receiving vat checks its current facts with opcode 17, then applies the pinned pure continuation to the numeric observations, ground witnesses and local root with opcode 20. A returned ground receipt can be used by an application at its own protected effect boundary. [Two-vat example](../examples/circle_warrants.py) · [Resident API](../runtime/circle_warrants.py) · [Ground and hole theorems](../hol/circleTransportWarrantScript.sml) · [Joint native circle and vat receipts](../cake/circleTransportWarrantWireScript.sml) · [Typed continuation and repair](../attic/cake/circleWarrantContinuationScript.sml)

## Portable programs and packet conventions

A path is a finite list of signed turns. The empty path acts as identity. Joining concatenates, and inversion reverses the list and negates each turn. The compiler computes a signed degree for endpoint action. A cut keeps each intermediate ticket. Resuming under a changed law validates the incoming trace, replays its prefix from the seed in the receiving law and evaluates the remaining segment. Staged clock changes with path extension give exactly the same serialized result as their composite. [Cut semantics](../hol/circleTransportCutScript.sml) · [Canonical packet laws](../hol/circleTransportWireLawsScript.sml)

The standalone worker reads one whitespace-delimited vector of decimal naturals from standard input. `[41,1]` announces the service and returns `[1,41,1]`. Command packets begin with `[41,1,opcode]`. Each signed integer occupies two words, `[0,n]` for $n$ and `[1,n]` for $-(n+1)$. A path or trace begins with its number of signed entries. A frame contains the law (old 0 or grown 1), seed, complete path, cut index and consumed trace, in that order.

| Operation | Arguments after opcode | Payload after success word 1 |
| --- | --- | --- |
| 0 degree | path | signed winding |
| 1 join | first path, next path | concatenated path |
| 2 reverse | path | inverse path |
| 3 apply | law, seed, path | signed ticket |
| 4 suspend | law, seed, path, cut | frame |
| 5 advance | frame, later cut | frame |
| 6 losses | frame, receiving law, modulus, count, cut indices | count and ordered lost indices |
| 7 reframe | frame, receiving law, same or later cut | frame |
| 8 extend | frame, receiving law, extra path | frame at the extended endpoint |
| 9 verify | frame | empty |

A complete frame that fails replay, a requested rewind, or a query beyond the consumed cut returns `[0]`. Malformed vectors, including surplus words, return `[2]`. The signed format gives zero a unique representation. The JSON frontend also supports `--packet` to print the wire form. [Source notation](../calculus/circle_transport.py) · [Executable grammar](../hol/circleTransportWireScript.sml)

## Connection to the reflected calculus

Cubical Agda assigns a winding to any closed reflected ticket transformer at the based circle interface and constructs a representative with the same action on the old and grown ticket fibers. The standalone CakeML worker accepts authored signed itineraries and their canonical endpoint degrees. The Agda theorem supplies the denotational classification of the higher-order fragment. HOL4 proves the concrete interpreter, including its entire resumable frame, under the shared signed convention. Degree alone records the point-to-point action. A program that needs an intermediate cut also has to archive an itinerary. [Reflected classification](../cubical/ReflectedWindingClassification.agda) · [Agda packet interpretation](../attic/cubical/InteractionPacketClock.agda) · [HOL4 signed action](../hol/circleTransportScript.sml) · [CakeML closure](../cake/circleTransportExecutionScript.sml)

The package contains the serialized CakeML declarations, the decimal-word harness and deterministic arm8 and x86-64 assembly archives. `ct_wire_returns` covers all natural-word inputs, including refusals. `cake/circleTransportWorker --check` with the pinned CakeML compiler rederives both assembly archives. [Launcher](../cake/circleTransportWorker) · [Artifact hashes](../cake/generated/circleTransport.sha256)
