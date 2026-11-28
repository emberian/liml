# What a saved key conversion carries

The source checkpoint, the closed image and the outstanding offer answer three different questions. The checkpoint records which computation was in progress. The closed image identifies the declarations from which the program will obtain its four operands. The offer adds the observable route and the key and warrant issued to the other vat. The receiving vat can supply its reply and current grant table independently. [Running the commands](GENERATIVE-FRAMES.md)

## The source step

A checkpoint contains the full raw source and an ordered history. Each stop records a redex occurrence in its annotated key and the exact serialized result of contracting that occurrence. The root occurrence is the empty list. The two children of an application or pair are numbered 0 and 1. Under a lambda, projection or ascription, 0 enters the term. Application of a lambda substitutes through binder and result annotations, and the two pair projections retain the selected component. For example, applying a lambda that projects the first field of a dependent pair leaves an actual projection to run after parking. The injective prefix code distinguishes that pending projection from its fully normalized key. [Contraction relation](../cubical/GenerativeKeyContraction.agda) · [Codec and inverse](../cubical/GenerativeKeyCursorCodec.agda)

A resume checks the original declarations and all four raw operands, then replays every named step and compares each encoded residual to its stored tree. Replacing an early discarded annotation with a well-typed alternative can preserve the final key while failing this check. Subject reduction supplies the new key judgment. The written key equation converts the original warrant and changes the declaration of the incoming reply. Retelescoping moves the destination and the callback under this new declaration. For every supplied flat environment and clock, compiling that residual yields the same complete native image as compiling the original request. The arrow that witnesses this equality is typed before any addresses are assigned to the key binders. [Saved request and image stability](../cubical/GenerativeKeyCheckpoint.agda)

A verified prefix and suffix concatenate into a replay accepted with their exact endpoint. Splitting an accepted history at a given length recovers a unique intermediate program with its annotations. Grouping multiple advances changes the parenthesization of the interpreted key path. The paths are themselves equal, so staged and uninterrupted transport of an independently supplied witness agree. Cancelling that internal history recovers the external retargeting path. A trusted source archive supplies the history being checked. A different coherent source and history can describe another execution. [Trace replay, splitting and uniqueness](../cubical/GenerativeKeyTrace.agda) · [Composition of higher transports](../cubical/GenerativeKeyTraceCoherence.agda)

At a proof-valued cut, the source-key step transports the *actual* outgoing warrant along its interpreted key path. To resume with an independent incoming ticket, one can supply proofs on either side and a path relating them over that key change. Under this hypothesis the original and resumed callbacks produce equal proof objects, even when a reply admits distinct witnesses. The observable external clock is supplied separately. [Checkpoint warrant and continuation](../cubical/GenerativeCheckpointWarrants.agda) · [Physical transport and observable clock](../cubical/GenerativeNativeHandoffClock.agda)

## Closing a program

At an environment of numeric names and tickets, normalization reduces the four operands to de Bruijn selectors once. The received ticket extends the scope of the last two. Source syntax may contain internal functions and dependent pairs. A higher-order source environment can itself be closed by supplying a typed substitution into the flat target. Substitution checks every captured term and its declared dependency. A general substitution can change the selected key or callback. A prefix extension that preserves the old values carries a stronger guarantee about the retained plan. [Ground normalization](../cubical/GenerativeGroundSelectors.agda) · [Closed plans](../cubical/GenerativeNativePlan.agda) · [Regrafting a key checkpoint](../cubical/GenerativeNativeClosureCheckpoint.agda) · [Higher-order closure evidence](../cubical/GenerativeNativeCaptureEvidence.agda)

The common Agda and HOL4 representation is a list of naturals.

```text
key-slot  permit-slot  destination-slot  callback-slot
home-bit  route-length  route-bits...
row-count  [tag  owner  value]...
```

Rows are ordered oldest first. A name row is `[0,0,address]`. A ticket row is `[1,owner,witness]`, where the owner index counts back from the newest declaration in *that row's prefix*. A successful selector checks the declaring name's ordinal and address. Consequently two captured names with the same numeric address keep their separate authorizations for typing a program. The grant service has a different granularity. It sees triples of port, address and witness, so a single grant at identical coordinates can cover multiple uses. [Ownership proof](../cubical/GenerativeGroundOwnership.agda) · [Store codec](../cubical/GenerativeGroundStore.agda) · [Native scope invariant](../hol/generativeScopeOwnershipScript.sml)

Agda proves selection and denotation for every authored closure in this representation. HOL4 proves what the native decoder and compiler do for arbitrary word input, including malformed input. For a compiled callback the same plan works for every future reply. The Python command obtains the word image by evaluating the Agda encoder and feeds it to the CakeML service. These two mechanizations meet at the shared word format. A cross-kernel translation of Agda proof terms would be an additional result. [Agda encoder](../cubical/GenerativeNativeImage.agda) · [HOL4 word protocol](../hol/generativeFrameWireScript.sml) · [CakeML translation](../cake/generativeFrameTranslationScript.sml)

## What is owed at the current cut

For an outstanding offer and a concrete incoming reply, the receiving vat needs the following coordinates.

1. The home grant for each original ticket row.
2. The remote grant for the transported outgoing warrant at the issued key.
3. The remote grant for the independently delivered ticket at that key.
4. The home grant for that ticket after transport back to the lexical cut.

The continuation produces the output grant at its chosen destination from the lexical grants and the returned home grant. At a Boolean grant table this yields an equivalence with the complete delivery check. At a proof-valued service it constructs a particular output witness. Removing duplicates and coordinates already present gives the exact finite residual. Revalidation uses the table at delivery, so an intervening revocation can block a formerly issuable request. [Source cut equivalence and output warrant](../cubical/GenerativeNativeCut.agda) · [Native minimality and resume theorem](../hol/generativeFrameAdmissionScript.sml) · [Debt query](../hol/generativeFrameInquiryScript.sml)

A growing reply fiber asks a stronger question. Fix successful resumptions on the old cases. To resume on *every* case of a glued enlargement, one must cover each newly reached remote or returned-home coordinate that existing cases and captured grants do not pay. With a Boolean table, overlapping cases that reach the same coordinate create one obligation. With proof-valued policies, chosen witnesses must also agree along the paths on the overlap. A predicate can inspect the callback's computed warrant, so this agreement can change whether its proof extends. The theorem allows arbitrary old and fresh case types. A single delivery runs one actual branch. [Universal reply growth](../cubical/GenerativeFrameGrowth.agda) · [Predicate survival](../cubical/GenerativeNativeReplyGrowth.agda)
