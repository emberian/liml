# Equations for a suspended resident

A suspended request carries its key, warrant and callback. A reply determines the callback’s next cut. When the key changes, the path used to transport these data can affect which program resumes.

## One request through a clock change

From the repository root, run the finite CakeML worker through the source frontend.

```sh
python3 -m calculus.check calculus/examples/convert-request.json
```

The source asks for `q + 1`. The receiver uses `1 + q`. HOL4’s affine readback compares these open keys for every assignment. At `q = 12` both name statement 13. Two swaps bring the request back to port 0. The fact table admits warrant 41 and reply 23 at the required indices. The callback seals both, then reads the clock and returns 7. An empty route returns 1 with the same port, statement, tickets and result type. [Runnable request](calculus/examples/convert-request.json) · [Packet and evidence semantics](calculus/README.md) · [Completeness of open-key readback](hol/requestKeyNormalScript.sml)

In the finite `transport-request` operation, a single swap pushes warrant 100 to 101. The service supplies reply 201. Pullback gives 200 to the saved callback, which seals and returns it at the origin. All four indexed memberships are checked against the supplied fact table. On a later cut the identical receipt survives exactly when those memberships and the ground facts used by the two keys, the callback and its result type still hold. Two such calls compose when both intermediate tickets agree. The direct move supplies the full clock to the original callback, which may change its return value. [Source action on both tickets](cubical/TicketCompilation.agda) · [Ticket action](hol/requestTicketActionScript.sml) · [Composition law](hol/requestTicketCompositionScript.sml) · [One-swap input](calculus/examples/transport-request.json)

## What a key equation moves

The reflected calculus mutually generates contexts, keys, types, substitutions and terms. A key equation can act inside the index of a type, a telescope and a command. Generated paths express substitution and β rules for functions, pairs, Booleans, transport and splicing. [Generated syntax and its model](cubical/ReflectedCalculus.agda)

Write `F(q)` for the type of replies to key `q`. Along `p : q = q′`, transport pushes a warrant into the permissions for `q′`. To reopen the old callback, the source substitutes a new reply of type `F(q′)` backwards along `p` under its reply binder. This gives a path of successor cuts and a dependent path between the callbacks, their plays and their results. In a two-port model, a change of clock sends the reopened callback to a different room. [Request conversion](cubical/RequestConversion.agda) · [Reply-dependent routing](cubical/RekeyHolonomy.agda)

Let `l : a = a′` and `r : b = b′` normalize the endpoints of `p : a = b`. Running backwards along `l`, then along `p` and forward along `r`, gives the corresponding route between normal forms. This is an equivalence of path spaces. The dependent equivalence moves receipt comparisons to comparisons over the new route. Authored images supply endpoint normalizations, and a typed request transports its full clause in the resulting square. [Normalized residents](cubical/NormalizedResident.agda) · [Composition of route changes](cubical/ResidualConversion.agda)

When the reply fiber grows, each fresh reply needs a successor cut and a program there. Every identification at the old/new boundary needs a path of cuts and a path of programs over it. These obligations classify extensions of the saved callback. They specify precisely what a donor vat would have to supply. [Growing reply fibers](cubical/GrowingRequest.agda)

## Which normalization problem?

| Input | What can be computed or proved |
| --- | --- |
| A generated conversion derivation in the full pure syntax | Flattening produces a chain of signed primitive steps under their substitutions. Reading back and flattening again is stable. The chain denotes the same path as the original proof, so transport in every dependent receipt family agrees. [Normalization of derivations](cubical/PureConversionNormalization.agda) · [Effect on the entire request](cubical/RequestNormalization.agda) |
| Open simply typed functions over keys and tickets | Normalization by evaluation computes a β-normal, η-long term under binders. Equal normal forms yield a source conversion derivation. Unequal forms refute one. [Pure functions](cubical/PureLambda.agda) |
| The oriented rules for dependent pure terms | An erased syntax measure strictly decreases along every permitted forward source step. The erased term has a computable normal form. Lifting this to a reachable typed normal form uses a source redex selector. Two orders of reducing nested explicit substitutions can produce distinct, irreducible typed terms that remain convertible. This pair refutes a conversion-invariant selector of reachable representatives under those rules. [Source termination](cubical/PureSourceTermination.agda) · [Critical pairs](cubical/PureCriticalPairs.agda) |
| Branch reductions on resident images | The branch rules terminate. Classify each guard as true, false or open and supply the corresponding head evidence. For images authored with those certificates, reduction computes a reachable, irreducible normal body. For arbitrary semantic-indexed guards, even mere existence of such reachable forms for every body implies the weak limited principle of omniscience, here deciding whether any Boolean sequence is identically false. A nested reduction can also leave two distinguishable clock routes to one normal endpoint. [Authored images](cubical/ImageNormalization.agda) · [Constructive lower bound](cubical/NormalizationOmniscience.agda) · [Critical clock](cubical/CriticalClock.agda) |
| Closed keys built from atoms and binary gates | Readback takes a quoted tree to itself up to a path. For two quoted trees it reflects the existence of a path. With decidable atom equality and name-preserving generating edges, comparing tree shapes decides whether the quoted trees are connected. More general signatures can encode an arbitrary proposition in an edge between two closed names. [Key readback](cubical/KeyReadback.agda) |

For one freely generated clock turn, integer winding classifies the embedded clock loops. A route of winding `n` takes ticket `z` to `z + n`. The component solver gives the same canonical key for every winding, and an upper resident can still receive a proof that moves a ticket by any integer offset. [Winding and transport](cubical/ReflectedWinding.agda)

The presentation retains the site of a contraction. Contracting an identity at the root and contracting it under substitution can reach the same term with different clock readings. This distinction persists after the equations for composing and inverting named derivations are imposed. For any generated derivation, reading back its flattened chain gives the original path in the untruncated presentation. The emitted Boolean schedule acts on a watched port exactly as that original path does. [Route preservation](cubical/PureNormalizedRoutes.agda) · [Compilation of the observed schedule](cubical/PureSiteWord.agda) [Sites and clocks](cubical/PureConversionForms.agda) · [Presentation of conversions](cubical/PresentedPureConversion.agda)

## What a distributed callback may forget

The finite frontend’s `exact` policy exposes the authored word. Its `exchange` policy sorts idles before swaps separately on each side of admission. Both admit or refuse at the same ports. A callback observation survives exactly when it is invariant under within-block permutations, equivalently when it factors through the canonical word. A service consuming exact order needs the authored history. [Runnable policies](calculus/README.md) · [HOL4 schedule and refusal laws](hol/requestScheduleScript.sml)

An archive can retain a list of checkpoint blocks. Sorting `[swap]` then `[idle]` gives code 5. Sorting the merged block `[swap,idle]` gives 6 at the same port. Checkpoint boundaries thus matter even when the worker consumes a flat word. [Checkpoint schedules](hol/requestScheduleScript.sml)

In the cubical model, a set-valued callback descends uniquely to represented paths when it agrees on all words that realize the same path. A watched port descends. Two schedules exchanging disjoint reductions have equal routes and different exact logs, which rules out an exact-log observer on those paths. A source exchange requires its independence square. [Callback descent and the log obstruction](cubical/ScheduleDescent.agda)

## Reflection has a level and an observation

The grammar uses the mutual sorts and equation constructors familiar from quotient inductive-inductive types (QIITs). Its key paths retain higher structure, including integer winding. Interpreting those paths in a set of key names would lose the action on tickets. [Quotient inductive-inductive types](https://arxiv.org/abs/1612.02346) · [The reflected clock](cubical/ReflectedWinding.agda)

An upper resident can ask for a lower context, then a type in it, then a term at that type. It can request a conversion between two supplied terms. Each answer determines the next reply type. With a finite budget, an upper evaluator steps a lower closure and returns a residual. For every lower postcondition its successful plays factor into the observed prefix and a play from that residual. [Reflected judgments](cubical/ReflectedJudgments.agda) · [Stepping a reflected program](cubical/ReflectedProgram.agda)

An inspector of quoted code can demand an audit if *either* arm contains a request. Constant-branch β can erase the dormant arm and its audit. An inspector defined on presented executions must respect that β path. It can instead examine the requests actually issued on a play. The upper calculus consumes lower judgments through a resolver installed in its telescope. [Quotation and image round trips](cubical/QuotedResident.agda) · [The two auditors](cubical/ResidentInspector.agda)

An upper resident can return a proof between two occurrences of the same lower clock term. The receiver turns that proof into a lower identity term and uses it. Winding by an integer `n` moves the supplied ticket from `z` to `z+n`. The construction works in a tower with a separate interpretation at each finite depth. [Using the received proof](cubical/InternalClock.agda) · [Reflection on identity](cubical/ReflectedIdentity.agda)

## Remaining metatheory

Agda 2.8.0 checks the simply typed βη theorems with `--safe`. It reports `UnsupportedIndexedMatch` on some indexed clauses in the lambda modules. Those clauses compute on constructor inputs and can stay stuck on an input expressed as a cubical transport. The path-preservation results are theorems of the calculus. Judgmental reduction on every such input is a stronger property.

A general normalization theorem for the new higher inductive-inductive syntax remains open. Its terms have syntactically generated indices. The omniscience lower bound above applies to the earlier syntax with host-indexed guards. For the new syntax, a normalization proof would need a computability interpretation stable under substitution and displayed clauses for request binders, together with readback retaining observable paths. Altenkirch and Kaposi carry out the pure dependent construction using a proof-relevant logical predicate. Their result provides a starting point for the pure fragment. [Normalisation by Evaluation for Type Theory, in Type Theory](https://arxiv.org/abs/1612.02462)

The two native operations compile from HOL4 through CakeML. The Agda clock projection and the HOL4 ticket action share the low-bit representation and port equations. A verified translation of arbitrary reflected judgments, higher cells and donor programs to these native declarations remains open. The request examples use explicit finite fact tables.
