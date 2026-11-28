# Which program does a living image carry?

Suppose two vats disagree about what body an archived piece of code contains. The judgment service can ask for a body `t`, then ask for a proof that quoting that *particular* body gives the archive `z`. The second question depends on the first reply. Every complete play consists of the chosen body and its proof, and the resident returns that proof to the caller. The comparison statement is constructed by a typed callback installed in the service frame. Its inhabitant comes from the responding vat. [Resident and exact receipt theorem](../attic/cubical/ReflectedQuoteService.agda)

## Opening at a changed context

In the generated calculus, `box Γ t` captures an open term in its lexical telescope Γ. Splicing it at a substitution σ computes to `inst t σ`. At Γ itself, `reopen` splices at the identity substitution and transports the result along the type-identity path. Write `emit t` for the box and β for the proof that `reopen (emit t) = t`. [Source constructors and equations](../cubical/ReflectedCalculus.agda) · [Quotation operations](../attic/cubical/ReflectedContextualQuote.agda)

For a substitution σ from Δ into Γ, `rebase z σ` reopens the code, applies σ to its body, and emits the result at Δ. Two stages agree with their composite along the calculus's type-composition path. Consequently every finite nonempty sequence of these edits gives the same pair of body type and code as its single composite. A dependent client can carry evidence along that equality. Identity rebasing gives `emit (reopen z)`. These statements hold even though the type equation that would distribute an ambient weakening through every code type is refutable in this syntax. [Rebasing and fusion](../attic/cubical/ReflectedContextualQuote.agda) · [Weakening obstruction](../attic/cubical/ReflectedPullObstruction.agda)

The interpretation explains what a recapture can change. Write `run z host arg` for computing a closure at one environment and running it at another. Let σ also denote its action on environments. Then

```text
run (rebase z σ) host arg = run z (σ arg) (σ arg).
```

Preserving the original two-environment behavior is equivalent to supplying a path from this last value to `run z (σ host) (σ arg)` for each reachable pair. This criterion keeps the paths themselves. It can hold after a restriction even when it fails on the larger environment space. [Evaluation and the preservation equivalence](../attic/cubical/ReflectedContextualQuote.agda)

## When does one body account for the observations?

There is an exact description of the service's possible receipts. Put `r = reopen` and `s = emit`.

```text
(Σ t. s t = z)  ≃  Σ (p : s (r z) = z). cong r p = β (r z)
```

On the right the body is determined, and the proof must agree with the splice computation when reopened. For a set of bodies this last agreement is automatic. In a higher type it can exclude proposed paths. For the identity retraction of the circle, the generator is a loop at the correct point, and its nonzero winding rules it out as such a presentation. [Quotation fiber and circle obstruction](../attic/cubical/ReflectedQuoteFiber.agda)

The same question can start with a family of experiments `F Δ σ`, one for *every* receiving context and substitution. The experiment at Γ and the identity determines a candidate body. To present the entire family by one term requires agreement of all its splices with `F Δ σ` and a single comparison of that agreement with β at identity. The equivalence retains higher equalities among presentations. For a set-valued dependent diagnostic on code, a different theorem gives a unique factorization through the reopened body exactly when re-quotation preserves the diagnostic after transporting its index. For proof-valued diagnostics the transport comparison follows from proof irrelevance. [All-context splice experiments](../attic/cubical/ReflectedQuoteFiber.agda) · [Observer descent](../attic/cubical/ReflectedQuoteDescent.agda)

## What the next reflection stage can inspect

An inhabited judgment of the lower calculus, including a command or a conversion proof, can be stored as an upper name and boxed as upper code. The conversion statement includes its endpoints. If a clock path is archived with a mobile statement, paths between archives can move those endpoints and connect different winding numbers. Pin the statement, and equality of the stored proofs forces equality of winding. The itinerary can also be enacted as a closed term of one fixed upper identity type between boxed key programs. Interpreting that term recovers its exact signed winding. These observations use a specified interpretation of the upper names. A model with empty tickets refutes deriving a closed reply ticket from the name alone. [Judgment name, pinned statement and itinerary](../attic/cubical/ReflectedJudgmentNames.agda)

An upper command whose only input is an opaque ticket containing a lower closed Boolean term has a precise limitation. Running it once with unit tickets predicts the request count and result bit of *every* completed play in the judgment model. Request keys, the replies, and the existence of completed plays may still depend on the input. Thus even with further requests this interface cannot successfully return the correct bit on both lower literals. A proposed bit can instead be checked by requesting the specific lower conversion `t = bit b`. The actual upper command's plays are equivalent to those proofs. A total service for such reads would supply exactly a Boolean canonicity proof for the lower calculus. [Effectful observation and proof-carrying reads](../attic/cubical/ReflectedEvaluationObstruction.agda)

The proofs concern the stratified source calculus, its upper judgment interpretation, and the resident interaction semantics. A same-stage reflective evaluator, a lower canonicity theorem, and compilation of arbitrary higher quotation to the ground CakeML worker remain open.
