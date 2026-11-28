# The resident calculus

A living image contains an open program, a term naming its current cut, and a type family describing what it can return at the cut where it finishes. A resident that restores another image must be able to supply the archived program's variables. Its own run can determine both their values and the path from the reconstructed cut to the live one. [Language entry point](cubical/Resident.agda) · [Executable ground language](calculus/README.md)

## Form a program

Fix a type of names and cuts `X`, a family of evidence `F : X → Type`, and a policy `gate : X → X → X` naming the authority required for a request. A deployment can include the root, statement and version in a name. Work in a telescope Γ in which each declaration may use the declarations to its left. The mutually defined judgments form a telescope, a type, a term and a simultaneous substitution. Their constructors include dependent functions and pairs, Boolean elimination, paths, coercion along a path of names, coercion over a square, and contextual quotation/splicing. Substitution under a binder lifts the substitution and preserves the newly bound variable. Their semantic indices live in Cubical Agda. [Pure judgments and conversion](cubical/DependentSyntax.agda)

For terms in Γ, write `b : Body Γ x A` when the body starts at cut `x` and may return an `A` at its final cut. There are three instructions.

| Instruction | Typing rule |
| --- | --- |
| `finish e` | At cut `x`, supply a term of `A x`. |
| `choose f arms` | Supply a Boolean term and a body for each answer. The two branches can perform different subsequent interactions. |
| `demand q permit route k` | Supply a name `q` and a warrant of type `F (gate x q)`. Under the new binder `reply : F q`, compute the next cut with `route` and type `k` at that cut. |

An `Image` packages the body with its typed cut and its result-family derivation. Instantiating an image acts under every request binder. Instantiating it twice denotes the same open program as supplying the composite substitution. Completed runs have the same receipt space in the source and in the interaction semantics. The return-value comparison lies over the path relating their endpoints. [Rules, instantiation and adequacy](cubical/ResidentLanguage.agda)

## Keep the continuation at the run that owns it

`Following B b` gives each returning leaf of `b` another source body, written in that leaf's telescope. In a program that asks twice, the second reply's type can depend on the first. The continuation can inspect both. Execution composes by `graft`. The language proves

```text
Run (graft b k) γ  ≃  Σ (ρ : Run b γ). Play (residual b k γ ρ).
```

Both round trips act on the full receipts. The left side can be split without supplying a guessed intermediate state. The source-level associativity proof permits regrouping multiple grafts. A path between histories acts on the remaining program, and a square between such paths acts on those comparisons. With two anonymous ports, a resident transports its warrant out along a path, asks, then transports the reply back. Changing the higher input changes which port a second resident can read from the result. [Sequencing and continuation transport](cubical/ResidentLanguage.agda) · [Transported request and reply](cubical/TypedHandoff.agda)

## Restore an image by running another image

A `Landing Γ x Δ y` supplies a typed substitution from the live telescope into the archived telescope and an object-language path from the reconstructed old cut to the current cut. Substitution may identify or discard variables. The path accounts for how to interpret the instantiated program at its new cut. The theorem `two-landings` composes the substitutions and the two chosen paths and identifies the resulting program interpretations.

A repair computes such a landing at every successful leaf. It can ask for more evidence and choose its route based on the reply. `restore repair evidence saved` constructs a source program. Each of its runs decomposes into a run of the repair and a run of the archived code at that particular arrival. `at-arrival` identifies the continuation with the archived code applied to the recovered environment and transported along the actual path. `chain` allows the image being restored to be another repair. The warrant for dispatch and the reply type are supplied by the signature. An application that needs Candle admission in a reply must put the statement, its cut and the checked witness into that interpretation. [Reconstruction and composition](cubical/ResidentReconstruction.agda)

A source term witnessing equality of two clock comparisons induces a path between the two rebuilt bodies. A term comparing such witnesses acts one dimension higher. Transporting an actual run along the resulting body path also transports its returned value over the changing final cut. See `HigherLanding.square`, `cube` and `carry-return` in the reconstruction module.

## Persist across turns

A persistent image exposes a finite source body and the next image at each returning leaf. The successor's environment contains the replies and the returned value. A completed turn has a syntax-derived bound on requests. A session can keep yielding turns indefinitely. Its full finite observations comprise a tower, with paths specifying how each longer observation restricts to the previous one. Compatible towers reconstruct sessions with the original compatibility evidence. The proof uses full observations, which include information absent from a screenshot's public display. HOL4 gives a corresponding reconstruction theorem for streams of local machine steps, accepted offers, and restarts from actual return values. Neither model assumes that a particular peer will reply. [Source turns and inverse limit](cubical/PersistentImage.agda) · [HOL4 machine checkpoints](hol/persistentResidentScript.sml)

## Calculate the residual when the fiber changes

Suppose a new chart is glued to the old chart along an overlap, and `s` is the saved section. The fiber of restriction over `s` is equivalent to a section over the new chart together with a dependent path agreeing with `s` at each shared boundary point. Empty overlap removes the compatibility obligation. Nontrivial overlaps can make an entire extension impossible even when every new point has witnesses.

The source language implements the two stages as demands. Its first reply selects the type of the second request. It applies the pushout eliminator, supplied as a typed parameter, to the two replies. The evaluator itself is the forward map from runs to extensions of `s`. With two ports and two seams, one seam can require equality while the other swaps the ports. Neither local choice completes a run. This distinguishes absence of a global reconstruction from a temporary network wait. [Source program and equivalence](cubical/GrowthResident.agda) · [Growth, recharting and composition](cubical/FiberGrowth.agda)

## Change what a program can observe

Different foliations can supply different worlds, admissible questions, reply families and observation types. In `ViewChange.Along`, a change of protocol maps worlds and commands forward, reconstructs an old reply from each new reply, and supplies a path comparing the two successor worlds. A separate result map sends values to the new result family. Every run in the new protocol then determines an old run, and its answer compares to the *mapped* old answer at the computed endpoint. Choosing that comparison is part of the program's interpretation. A missing reconstruction at a new reply is an obligation. [Interpretation between protocols](cubical/ProtocolInitiality.agda)

For a restriction of set-valued cases, coverage is the exact condition for both existential and universal quantification to commute for every pulled-back predicate. Recovering selected witnesses also depends on the space of lifts. Two new labels can both restrict to the same old one; exchanging them preserves every old truth and moves either candidate for a preferred lift. Even complete visible *traces* can forget when a choice became available. An early commitment and a later choice admit the same two completed observations, but only one program has a common intermediate cut from which both continuations remain possible. A policy that must succeed against another vat is consequently a stronger object than a set of successful runs. [Quantifier and witness comparisons](hol/fiberComprehensionScript.sml) · [Branching cuts](hol/dynamicBranchingScript.sml) · [Policy and observation](hol/dynamicGameScript.sml)

## Interpret and execute

For fixed names, evidence families and gate, the raw four-sort syntax has a displayed induction principle. A model specifies a method for each constructor and its typed recursive premises. The whole-source interpretation then supplies the return, choice and dependent-demand methods over the chosen pure interpretation. `language-initial` states contractibility of this joint interpretation space, including its computation witnesses. One can count source constructors and distinguish a term from explicit substitution by the identity, even though a generated conversion relates them. The raw universal property retains that distinction. [Pure structural induction](cubical/PurePresentation.agda) · [Raw algebra and conversion](cubical/PureAlgebra.agda) · [Combined language](cubical/LanguageInitiality.agda)

For the indexed interaction signature, any interpretation is determined by what it does on return and on a dependent request. For the source effect grammar the operations are return, choice and demand under its typed extension. In both cases the respective space of interpreters *including their computation proofs* is contractible. In the source result the pure operations and semantic indices are fixed. A path between two interpreted requests is precisely a path of keys, compatible warrants, compatible routes over the changing replies, and compatible continuations over those routes. [Protocol interpreters](cubical/ProtocolInitiality.agda) · [Source interpreters](cubical/SourceInitiality.agda) · [Request equality](cubical/SourceEquations.agda)

At a fixed telescope, cut and result family, an untruncated higher-inductive presentation takes source bodies as points. Boolean branch reductions give paths. A specified square relates reducing independent branches in either order. The map-out theorem requires the corresponding point, edge and square methods, and the protocol interpreter supplies them. This licenses those equations even when observers carry higher information. Each additional effect equation requires its own boundary and coherence argument. For example, proving that two programs return the same value does not give a square exchanging their permission checks. [Presented images](cubical/PresentedImage.agda)

HOL4 defines the finite executable calculus and checks its source typing, substitution, operational semantics and exact canonical ground receipts. The CakeML translation executes the finite ground checker and closed instantiation. In the finite dynamic model, an archived derivation stays at its original address through any run. Using it at a new cut still checks the current scope, grant and statement. A rejected regraft retains the proof without writing. [HOL4 foundations](calculus/FOUNDATIONS.md) · [Wire adequacy](cake/calculusPacketCanonicalScript.sml) · [Dynamics and guarded resumption](hol/dynamicMachineScript.sml)

There is a mechanized overlap. For the symbolic ground return/await-bind fragment, `compile-correct` constructs a source image and preserves the space of successful receipts and the result observed on them. It specializes open derivations in an admissible environment at a fixed profile. It mirrors the native syntax inside Cubical Agda. The HOL4 translator certificate covers the actual numeric checker in CakeML. A refinement relating the two prover encodings all the way to machine code, including changing cuts and denial, remains open. [Ground embedding](cubical/GroundEmbedding.agda) · [HOL4 translation](cake/vatTranslationScript.sml)

A resident can also request a lower-universe code and use a typed resolver to ask for data of its decoded type. The signature has two predicative Tarski universes with dependent functions, pairs and identity codes. The program's complete receipt space decodes to a pair consisting of a code and data at that code. These universes are supplied by the signature. Initiality and univalence for universe codes as primitive syntax remain open. [Universe formation and decoding](cubical/ResidentUniverse.agda)

A simultaneous presentation across contexts would need a conversion of a request key to change the types of its warrant, reply, route and continuation coherently under substitution. The request-equality theorem gives those semantic boundary data. A syntax that generates all the intended equations together, its normalization theorem and a decision procedure for its judgmental conversion remain open. A concrete custodian is responsible for providing the finite profile that the native checker consumes. Candle checks its statements and the vat checks authority at use. The higher semantics supplies source judgments about what a custodian would have to implement.

## Equations inside an image

A resident can ask for a source body and then for a proof that quoting the returned body gives the archived code. The complete receipts characterize exactly which re-quotation paths present the archive. A second theorem characterizes when one body accounts for its splice experiments in every receiving context. Rebuilding that body along a sequence of substitutions preserves its dependent type through composition. [Contextual quotation, proof-carrying reads and their limits](CONTEXTUAL-QUOTATION.md)

The reflected request calculus now has a separate Boolean completion with a mapping property and a substitution-stable readback for open guards. Every original command returning a ticket at its final cut maps to a guarded normal tree, including commands with an unresolved guard under a reply binder. Its semantics agrees with the original in every substituted environment. Relative pure normalization covers exposed computation rules. A full dependent term normalizer, an internal universe of normal forms, and a category-with-families structure on all completed types remain open. [Guarded normalization and exact scope](EQUATIONS.md#open-boolean-guards-under-substitution)

The [equational calculus](EQUATIONS.md) gives the normalization theorems and their scope, the action of conversion on a dependent request, and the native callback interface. It also describes the generated higher inductive-inductive syntax and its reflective tower. [Public metatheory](cubical/Resident.agda)

## Build

Use the HOL4 and CakeML settings in the [repository build instructions](README.md#recheck-the-proof-and-compiler-boundaries). Set `AGDA` to Agda 2.8.0 and `CUBICAL_DIR` to the cubical v0.9 source directory (or register that library locally). `make metatheory` checks all HOL4 theories, checks the CakeML translation against the shipped compiler input, and checks the safe cubical modules. The public ground checker runs with the packaged native worker through `python3 -m calculus.check`.

The four-sort induction is the expensive cold step. On the development host Agda reached about 31 GB RSS while checking `PurePresentation.agda`. Keeping its compiled interface makes subsequent changes to handlers and models substantially cheaper. The combined initiality theorem checked with a 4 GiB heap limit against the cached pure proof.
