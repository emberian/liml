# Replaying a predicate read across kernels

Suppose three views of a history have read maps `s : C → B` and `r : B → A`.
A predicate `P` on `A` can be read from `C` in two steps, or along the
composite. The article proves equality of the two operations, abstracting over
all three types, both maps, and the predicate.

```text
(λP r s x. (λy. P (r y)) (s x)) = (λP r s x. P (r (s x)))
```

This is the composition law for precomposition. It applies wherever both maps
are total. Extending evidence over a newly admitted history requires additional
information about that history. The separate theorem `repair_composes` in
[the fiber model](../../hol/fiberEvidenceScript.sml) reasons about those
obligations. This article transfers only the equation displayed above.

From the repository root, run the HOL4 checks with

```sh
HOLDIR=/path/to/HOL python3 candle/articles/check.py
```

For independent replay through the Breadstuffs OpenTheory importer, use

```sh
HOLDIR=/path/to/HOL python3 candle/articles/check.py --breadstuffs /path/to/breadstuffs
```

The second form uses the checkout's `metatheory/lean-toolchain` through
`elan`. A local copy of its entire unchanged `OTPoC.lean` runs its bundled
checks and reads this article through its `OT_ARTICLE` argument. The driver
puts the compiled module and generated articles in a temporary directory.

[export.sml](export.sml) calls HOL4's beta conversion and abstraction rules
and records each step in OpenTheory v6. It also produces a control article
that changes only the claimed right-hand side to a fresh variable. The
genuine article must reproduce [reindex.art](reindex.art) byte for byte.
[replay.sml](replay.sml) starts a fresh HOL4 reader, permits only equality,
booleans and function types as primitive names, refuses all article axioms
and definitions, and checks the exported sequent against an independent goal.
Lean checks that its generated proof inhabits a separately written
proposition, interpreting HOL booleans as propositions. Both readers must
reject the changed conclusion. The driver prints Lean's actual axiom
dependencies for this declaration. With Breadstuffs at `93f2893d8` and Lean
4.35.0 it reports `Quot.sound`, used by Lean's function extensionality. The
article contains zero `axiom` commands.

The serialization code covers the two proof rules used in this example.
Replay verifies the concrete statement without trusting that code's output.
The tested receivers are the HOL4 and Lean kernels. Candle's resident
proof templates live [one level up](../README.md). The separate CakeML
OpenTheory checker would supply another receiver once its executable and
the appropriate theory interpretation are integrated.
