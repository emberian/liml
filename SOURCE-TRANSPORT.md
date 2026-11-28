# Opening and moving a written request

The question “what survives this port?” has three inputs here. A telescope declares the names and licenses available to the program. A substitution supplies a program for each name in the old telescope. A run supplies a world and a clock path. Keeping them separate lets a receiver distinguish a missing lexical license, a new case in a reply family, and a change in what a continuation actually observes.

## Admission before reduction

Consider two requests whose key expression applies a constant function to a ticket. In the first, its argument must be a ticket for the originating key. In the second, it must be a ticket for a sibling key. The caller holds only the originating ticket. The requests have identical erased terms and identical normal forms. Their annotated source differs at the argument type. The receiver admits the first and rejects the second while checking the key, before it even asks for the outer warrant. This example explains why a screenshot keeps its source annotations through suspension. [Two requests at one cut](cubical/GenerativeAnnotatedAdmission.agda)

A cold image supplies an erased arity spine, a separate list of declaration trees, and four unindexed operand trees. Variable references are natural numbers. Each declaration is checked in the preceding scope. The decoder can reject a missing slot, an elimination at the wrong arity, or a well-scoped source that fails a dependent judgment. Using the same spine, any two successful parses of one operand tree yield the same annotated program. Every typed request has a wire image, and every successful opening of that image restores all four original operands, including their redexes. The input format here is a first-order tree. [Scope and arity decoder](cubical/GenerativeWire.agda) · [Cold image](cubical/GenerativeWireImage.agda) · [Request round trip](cubical/GenerativeWireRequest.agda)

## What a regraft must pay

A regraft supplies a finite list of replacements at the receiving cut. The required family of each replacement comes from substituting the earlier replacements into its declaration. Substitution traverses the program and all family annotations. In the continuation it also lifts the map through the incoming reply binder. An admitted source yields an admitted replacement whose synthesized result family converts to the substitution of the original result family. Composition acts on the original annotations, including ascriptions and ignored arguments. [Admissibility of substitution](cubical/GenerativeAnnotationMovement.agda) · [Four-operand regraft](cubical/GenerativeAnnotatedRegraft.agda) · [Composition on source](cubical/GenerativeAnnotatedRequestAction.agda)

The reverse implication distinguishes several kinds of port.

| Change of cut | What the receiver can recover |
| --- | --- |
| A paid map there and back that restores this packet | The identical first missing obligation, including the distinction between an accepted warrant and a refused callback. Other source packets can behave differently. [Packet-specific reflection](cubical/GenerativeRegraftReflection.agda) |
| Adding a fresh, formed declaration | For every previously written packet, the same first missing obligation. This holds even when the fresh fiber has no inhabitant available to pay for a return map. More generally, an injective renaming that reindexes declarations exactly has this property. [Fresh admission](cubical/GenerativeFreshAdmission.agda) |
| Sending the two old key slots to one new slot | The previously refused sibling annotation now admits the issued ticket. A paid return map restoring even this single refused packet would give a ticket at the old cut and leads to a contradiction. [Constructive counterexample](cubical/GenerativeRegraftCollapse.agda) |

For renamings that respect declared types up to conversion, slot injectivity is also necessary to reflect **all** formed family conversions. The finite survey either proves that general reflection law or supplies two formed source families which first become convertible at the receiver. This is a statement about what a program *can* distinguish. The condition for a particular archived request may be weaker. [Reflection criterion](cubical/GenerativeFamilyRenamingCriterion.agda) · [Proof-producing survey](cubical/GenerativeRenamingSurvey.agda)

## How much source does the receiver need?

The source compiler collects the free slots of the four operands, including references in annotations. For each retained slot it recursively includes all slots mentioned in the annotation that declared it. The compiler emits a smaller telescope and four reindexed operands. Embedding the result back gives the exact original source. The smaller receiver reports the same admission stage for accepted and refused frames alike. Every dependency-closed set of original slots that can carry those same four trees contains the computed slice. This minimality concerns the written program, so an argument discarded by evaluation can still demand a slot. [Dependency closure](cubical/GenerativeSupportClosure.agda) · [Source slicing and minimality](cubical/GenerativeRequestSlice.agda)

## Which run is being restored?

Two vats can reconstruct different certificates for admitting the same annotated source. At the same world, their reconstructed dispatches agree all along the key conversion, including the grant and the continuation applied to a received witness. Installing a checked raw shipment also agrees, along the actual family path, with substituting the realized environment map. These are equalities of the resulting typed values and their evidence. They apply to higher-valued reply families. [Dispatch along the conversion](cubical/GenerativeRequestReceiptCoherence.agda) · [Wire replay adequacy](cubical/GenerativeWireReplayAdequacy.agda)

When the run takes an additional clock path, the archive restores the original unindexed operand packet and recovers that external path by removing the key normalizer’s prefix. In the two-port model, the identity and swap restore identical source. The forwarded warrant and the input delivered to the saved continuation distinguish the routes even when the far endpoint supplies the same reply. [Cold opening in the archive](cubical/GenerativeWireArchive.agda) · [Two-port execution](cubical/GenerativeAnnotatedClock.agda)

Growth *inside* the reply fiber asks a further question. Suppose old and fresh cases meet at a specified boundary and together form a pushout. For a fixed saved regraft, a proof-valued predicate extends precisely by giving a proof at each new case and a dependent path along each actual boundary identification. That path may inspect how the warrant moved. This extension theorem explains what to request from another vat after the syntax has already been admitted. [Exact residual for a predicate over reopened evidence](cubical/GenerativeDispatchGrowth.agda)
