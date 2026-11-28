# Editing a proof received from another vat

A resident asks another vat for a higher proof connecting two clock routes. Reversing that proof, using it twice, or dropping it changes which reply the suspended program can identify with another run. The program that edits the proof can be chosen before the peer replies.

For the circle clock, a closed comparison has an integer winding. The saved callback can observe it by transporting an independently supplied reply. Extending the old constant circle-valued policy across a face that identifies a run with its reverse also makes an integer observable. Each integer determines an actual regraft of the family together with its agreement on the old cut. A measured input contains the peer’s proof, its integer winding, and an equality certifying that coordinate at this installation. [Upper resident and returned proof](../attic/cubical/ReflectedGuardedClockQuestion.agda) · [Full space of repairs](../attic/cubical/ReflectedFaceRegraft.agda) · [Emission from measured proofs](../attic/cubical/CertifiedClockProgramRequest.agda)

## Run the same received proof through two editors

From the repository root, with Agda 2.8 and cubical-0.9 available, run

```sh
python3 -m calculus.clock_proof cubical/CertifiedClockProgramRequest.agda --symbol same-receipt-request
```

The Agda source supplies one checked peer response with winding +1. The first editor drops it and the second uses it twice. The closure produces windings 0 and 2. The whole resident cannot merge the two histories. Its delivered replies do agree once the receiving fiber identifies a loop with its reverse.

```json
{"left_winding":0,"right_winding":2,"whole_resident":false,"projected_reply":true}
```

A vat that already has an integer coordinate can invoke the native worker directly. This document reverses a proof used twice. Applied to winding −3 it yields degree −2 and winding +6.

```sh
python3 -m calculus.clock_proof - <<'JSON'
{"op":"run","program":["reverse",["then","incoming","incoming"]],"winding":-3}
JSON
```

The JSON editor grammar consists of `"incoming"`, `"stay"`, `["reverse", p]`, and `["then", p, q]`. For a comparison, use `{"op":"compare","left":{"program": p,"winding": n},"right":{"program": q,"winding": m}}` with JSON values in place of the variables. Add `--packet` to emit the natural-number input for another vat. The Agda path uses `AGDA` and `CUBICAL_DIR` when configured. The JSON path takes the incoming coordinate from its caller.

## What the finite compiler preserves

1. **An editor has a degree.** Its actual action multiplies every received winding by this degree. Composing two editors multiplies their degrees. For any type and any closed path in it, the path returned by an editor agrees with the corresponding signed number of traversals. More generally, any operation on loops of all small types equipped with naturality under every map has the pointwise behavior of a finite editor. This result keeps the distinction between an operation’s observable action and its own higher naturality witnesses. [Polymorphic normalization](../attic/cubical/ClockProofTransformer.agda) · [Action on the actual received proof](../attic/cubical/ReflectedClockProofProgram.agda)
2. **The requested observation sets the merge criterion.** Whole-resident compatibility requires equality of the two computed windings. Compatibility of the delivered loops in the grown fiber requires equality of parity. Each positive decision constructs the appropriate evidence in the model. Each negative decision refutes it. The underlying higher evidence spaces remain available. [Operational guard and the same-receipt counterexample](../attic/cubical/CompiledClockProgramRegraft.agda) · [Meaning of the response fields](../attic/cubical/ClockProofWireRegraft.agda)
3. **One probe can decide universal use of an editor.** Giving both programs winding +1 and inspecting the whole-resident bit decides whether their actions agree on every closed path, at every type of a selected universe. A failing probe already distinguishes them on the circle generator. The parity bit has a coarser meaning. [Universal probe theorem](../attic/cubical/ClockProofWireEquivalence.agda)

## Which changes of foliation must commute with the program?

If the vat can observe a circle coordinate, it can demand covariance under changes of the circle chart. Every pointed self-equivalence of the circle acts on winding by preserving or reversing the sign. The full space of integer-valued policies that commute with all such chart changes is equivalent to the space of tables ℕ → ℤ. A table chooses the output at each strictly positive magnitude. Covariance fixes its values at zero and at negative inputs. This classification includes the coherence evidence, since equality of integer coordinates is a proposition. [Chart action and classification](../attic/cubical/CircleChartPolicy.agda)

For example, a saturating policy sends every nonzero input to a single turn of the same sign. A receiving vat can read its measured proof and use the resulting coordinate to install the actual circle regraft. Recharting the receipt before making this choice yields the same regraft as recharting the installed result. No path-polymorphic editor can implement saturation. Winding +1 forces its degree to be +1, which would send +2 to +2. The distinction depends on which maps the observer must respect and which measurements its cut supplies. [Source-dependent repair and separating proof](../attic/cubical/ReflectedChartPolicy.agda)

## Install a chart program

The receiving vat can ask for an editor, then a higher proof, then a measurement with an equality tying it to that proof. The editor may inspect the magnitude, reverse orientation, saturate, or pass its result to another editor. The resulting lower term can be quoted and resumed in any receiving context. The full regraft, including its identification with the old family, commutes with every pointed rechart. [Three dependent requests](../attic/cubical/ResidentChartProofEditor.agda) · [Encoding and proof-consuming gates](../attic/cubical/CertifiedChartProgramRequest.agda)

This editor doubles the incoming winding. On the resulting magnitude two it pays seven turns in the resulting direction. Otherwise it saturates to one turn. A receiver supplying −1 gets −7, while a receiver supplying +2 gets +1. Zero stays zero.

```sh
python3 -m calculus.clock_proof - <<'JSON'
{"op":"chart-run","program":["compose",["linear",["then","incoming","incoming"]],["at",2,["set",7],["set",1]]],"winding":-1}
JSON
```

The four chart constructors are `["linear", p]` for an ordinary path-polymorphic program, `["set", z]` for a signed constant on positive magnitudes, `["at", m, yes, no]` for an exact magnitude guard, and `["compose", f, g]` to apply first `f`, then `g`. The JSON operation `chart-compare` takes the same two operands as `compare`. A higher-source example runs that composed editor and saturation on the same peer proof of +1. Their returned windings 7 and 1 allow the projected reply to merge while the whole resident requires different repairs.

```sh
python3 -m calculus.clock_proof cubical/CertifiedChartProgramRequest.agda --symbol same-peer-request
```

On any given finite selection of magnitudes, a finite program realizes any semantic table ℕ → ℤ. Its global behavior has a computable description. Outside a finite prefix it acts on positive inputs as a constant or multiplies by one integer. This holds under arbitrary composition, since a nonzero integer scale grows magnitude at least as fast as its input. [Finite interpolation](../attic/cubical/ChartProofTransformer.agda) · [Tail bound](../attic/cubical/ChartProofTails.agda) · [Extensional comparison](../attic/cubical/ChartProofComparison.agda)

Conversely, a cutoff, its finite table of exceptions and an eventual constant or slope suffice to construct source. After identifying programs with the same installed behavior, this describes exactly which covariant policies have finite source. The policy alternating between zero and one on successive positive magnitudes lies outside that class. Any finite selection of its values can still be reproduced by a finite editor. [Source construction](../attic/cubical/ChartProofMaterialization.agda) · [Exact semantic image](../attic/cubical/ChartProofExpressivity.agda) · [Alternation](../attic/cubical/ChartProofAlternation.agda)

A vat can save the editor as one default and a dictionary of candidate exceptions. A guard on winding magnitude a million contributes at most one row. When composing through nonzero slope, the compiler pulls each outer event back by exact division, keeping it only if that magnitude can be reached. A constant inner default lets it evaluate the second program once at that constant. Comparing two editors requires only their event positions and two consecutive inputs above them. The dictionary itself reopens as ordinary source and preserves the policy under every pointed change of circle chart. The size bound counts saved rows. Arithmetic on individual winding coordinates has a separate cost. [Compiler and row bound](../attic/cubical/ChartProofSparse.agda) · [Reopening the dictionary](../attic/cubical/ChartProofSparseSource.agda) · [Finite comparison](../attic/cubical/ChartProofSparseComparison.agda)

A directed circle change may wrap the clock several times. A chart program commutes with a particular change of degree `d` exactly when `f(d·n) = d·f(n)` for every incoming `n`. Even the double covering refuses saturation at +1. Requiring all pointed circle maps recovers exactly the signed-degree editors. [Directed admission and classification](../attic/cubical/ClockCoverPolicy.agda)

## Carrying observer claims between cuts

For a uniform program of degree `d`, suppose the source identifies windings modulo `m` and the receiver identifies them modulo `n`. Every receiving predicate respects old indistinguishability precisely when `n` divides `d·m`. Modulus zero asks for exact winding. On refusal the worker returns two concrete source windings, their equal old keys, and the distinct keys exposed to a receiving query. Doubling takes parity evidence to modulus four. Identity exposes a counterexample at windings 0 and 2. [Universal preservation](../attic/hol/clockProofRegraftScript.sml) · [Arbitrary result-valued observations](../attic/hol/clockProofReadoutScript.sml)

```sh
python3 -m calculus.clock_proof - <<'JSON'
{"op":"change-cut","program":"incoming","source_modulus":2,"target_modulus":4}
JSON
```

The native boundary carries program syntax and signed coordinates. Cubical Agda checks how this representation arises from a measured higher proof and a resident. HOL4 verifies the parser, arithmetic, whole and projected decisions on natural-word packets and the CakeML translation. Both sides check the word contract in their own kernels. [Cubical codec and evaluator](../attic/cubical/ClockProofWireMachine.agda) · [HOL4 transformer](../hol/clockProofTransformerScript.sml) · [HOL4 chart evaluator](../hol/clockProofChartScript.sml) · [Chart packet proofs](../attic/hol/clockProofChartWireLawsScript.sml)
