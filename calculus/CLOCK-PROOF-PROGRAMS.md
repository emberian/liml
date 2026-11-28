# Editing a proof received from another vat

A resident asks another vat for a higher proof connecting two clock routes. Reversing that proof, using it twice, or dropping it changes which reply the suspended program can identify with another run. The program that edits the proof can be chosen before the peer replies.

For the circle clock, a closed comparison has an integer winding. The saved callback can observe it by transporting an independently supplied reply. Extending the old constant circle-valued policy across a face that identifies a run with its reverse also makes an integer observable. Each integer determines an actual regraft of the family together with its agreement on the old cut. A measured input contains the peer’s proof, its integer winding, and an equality certifying that coordinate at this installation. [Upper resident and returned proof](../cubical/ReflectedGuardedClockQuestion.agda) · [Full space of repairs](../cubical/ReflectedFaceRegraft.agda) · [Emission from measured proofs](../cubical/CertifiedClockProgramRequest.agda)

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

1. **An editor has a degree.** Its actual action multiplies every received winding by this degree. Composing two editors multiplies their degrees. For any type and any closed path in it, the path returned by an editor agrees with the corresponding signed number of traversals. More generally, any operation on loops of all small types equipped with naturality under every map has the pointwise behavior of a finite editor. This result keeps the distinction between an operation’s observable action and its own higher naturality witnesses. [Polymorphic normalization](../cubical/ClockProofTransformer.agda) · [Action on the actual received proof](../cubical/ReflectedClockProofProgram.agda)
2. **The requested observation sets the merge criterion.** Whole-resident compatibility requires equality of the two computed windings. Compatibility of the delivered loops in the grown fiber requires equality of parity. Each positive decision constructs the appropriate evidence in the model. Each negative decision refutes it. The underlying higher evidence spaces remain available. [Operational guard and the same-receipt counterexample](../cubical/CompiledClockProgramRegraft.agda) · [Meaning of the response fields](../cubical/ClockProofWireRegraft.agda)
3. **One probe can decide universal use of an editor.** Giving both programs winding +1 and inspecting the whole-resident bit decides whether their actions agree on every closed path, at every type of a selected universe. A failing probe already distinguishes them on the circle generator. The parity bit has a coarser meaning. [Universal probe theorem](../cubical/ClockProofWireEquivalence.agda)

## Which changes of foliation must commute with the program?

If the vat can observe a circle coordinate, it can demand covariance under changes of the circle chart. Every pointed self-equivalence of the circle acts on winding by preserving or reversing the sign. The full space of integer-valued policies that commute with all such chart changes is equivalent to the space of tables ℕ → ℤ. A table chooses the output at each strictly positive magnitude. Covariance fixes its values at zero and at negative inputs. This classification includes the coherence evidence, since equality of integer coordinates is a proposition. [Chart action and classification](../cubical/CircleChartPolicy.agda)

For example, a saturating policy sends every nonzero input to a single turn of the same sign. A receiving vat can read its measured proof and use the resulting coordinate to install the actual circle regraft. Recharting the receipt before making this choice yields the same regraft as recharting the installed result. No path-polymorphic editor can implement saturation. Winding +1 forces its degree to be +1, which would send +2 to +2. The distinction depends on which maps the observer must respect and which measurements its cut supplies. This chart-dependent policy is proved in Cubical Agda. The native program grammar above implements the path-polymorphic editors. [Source-dependent repair and separating proof](../cubical/ReflectedChartPolicy.agda)

The native boundary carries program syntax and signed coordinates. Cubical Agda checks how this representation arises from a measured higher proof and a resident. HOL4 verifies the parser, arithmetic, whole and projected decisions on natural-word packets and the CakeML translation. Both sides check the word contract in their own kernels. [Cubical codec and evaluator](../cubical/ClockProofWireMachine.agda) · [HOL4 transformer](../hol/clockProofTransformerScript.sml)
