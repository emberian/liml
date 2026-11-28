# Which evidence survives a change of view?

Two OpenTheory articles let a receiving vat check laws about reading a history. Each article records a proof in the common language of HOL equality, booleans and functions. Both HOL4 and the Breadstuffs Lean importer replay the same bytes.

## Composing two reads

Reading a predicate along two total maps gives the same predicate as reading it along their composite. The article abstracts over the predicate, the maps and their three types. [Article](reindex.art)

```text
(λP r s x. (λy. P (r y)) (s x)) = (λP r s x. P (r (s x)))
```

## Reusing the carried part of a section

Let `old : S → O` and `fresh : S → F` read two views of a section. A decoder `join : O → F → S` must reconstruct every original section from its two reads. Given sections `u, v : S` with the same carried read, the second article proves the following sequent. [Article](residual.art)

```text
(λh. join (old h) (fresh h)) = (λh. h)     old u = old v
──────────────────────────────────────────────────────────
                 (u = v) = (fresh u = fresh v)
```

Thus equality on the fresh read is necessary and sufficient. The two views can overlap. The reconstruction premise concerns read pairs that actually arise from sections. If both views erase a distinction between two sections, that premise fails and a recipient cannot apply this rule. The rule compares fixed sections. Existence of a common witness when two cases merge requires a separate argument.

For a predicate on a sum of an old index type and a fresh one, take its two restrictions as the reads and case analysis as the decoder. Comparing the predicate with the constantly true predicate yields an exact quantifier law. Once `P` holds on every old case, it holds on the entire sum if and only if it holds on every fresh case. Either index type may be infinite or empty. [Lean derivation](Residual.lean)

The archived repair provides a concrete decision. The two target keys ask for arguments 11 and 12 at root 4. The statement for argument 11 is at root 4. The statement for argument 12 is at root 3. HOL4 applies the imported theorem to the two membership observations and decides the fresh one. Lean proves that *any* batch of additional rows completes this archive exactly when it contains the full key `[20, 4, 7, 12, 1]`. Both kernels reject the stale evidence and accept the archive's claimed supplement. The check covers all five semantic key fields after dropping the first three delivery fields. Trust in the source of the journal rows and authority to act at settlement are separate premises of the wider system. [Archived inputs](../repair-example.json) · [HOL4 specialization](Archive.sml) · [Fiber evidence model](../../hol/fiberEvidenceScript.sml)

## Reproduce the checks

From the repository root, run both kernels with

```sh
HOLDIR=/path/to/HOL python3 candle/articles/check.py --breadstuffs /path/to/breadstuffs
```

Omitting `--breadstuffs` runs the HOL4 checks alone. The driver regenerates both articles byte for byte and reads the archived JSON. For Lean it copies the unchanged Breadstuffs importer to a temporary directory, runs its bundled checks with its pinned toolchain, and typechecks the two imported theorems against independently written statements. Each kernel must also reject two altered conclusions. One replaces the composite read with a fresh variable. The other claims that agreement on the carried view suffices. [Replay driver](check.py)

The HOL4 recipient checks the complete sequent including its hypotheses, and refuses all article axioms and definitions. Both files contain zero `axiom` commands. With Lean 4.35.0 the composite-read theorem depends on `Quot.sound`, the residual theorem on `propext`, and the archived universal repair on both. These dependencies are printed by Lean on each run. The shared article uses ordinary homogeneous equality. A section whose reply type changes with its key would also need a specified dependent family, transport along key equality, and coherence for that transport. The existing Candle repair template checks a different, list-based residual theorem in the deployed prover. [HOL4 reader](replay.sml) · [Proof exporter](export.sml) · [Candle replay and trust boundary](../README.md)
