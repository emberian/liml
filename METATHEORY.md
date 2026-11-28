# Metatheory

This page states the theorems in this repository that carry weight, in ordinary terms, and says for each language whether anything runs it. Everything else the run proved is graded in [LEDGER.md](LEDGER.md). Problems that are not solved are in [OPEN.md](OPEN.md). There is no single calculus here: sections 1 to 3 are three unrelated HOL4 languages and sections 5 and 6 are two Agda ones.

## 1. The ground calculus (HOL4; runs in `vat-worker`)

Source: [hol/residentCalculusScript.sml](hol/residentCalculusScript.sml), [hol/residentCheckerScript.sml](hol/residentCheckerScript.sml), [hol/residentReductionScript.sml](hol/residentReductionScript.sml).

Terms, with de Bruijn indices: `RVar i`, `RLit n`, `RAdd a b`, `RLet t u`, `RKnown r q p` (three numerals), `RSeal r q p`. Types: `RNat` and `RGround r q`, where `r` and `q` are terms. Typing `rc_has J G t A` is parameterized by a relation `J` on triples of numbers:

- a variable has the type the context gives it; a numeral and a sum have type `RNat`;
- `RKnown r q p` has type `RGround (RLit r) (RLit q)` when `J r q p` holds;
- `RSeal r q p` has type `RGround r q` when `r` and `q` have type `RNat` and `p` has type `RGround r q`;
- `RLet t u` has the type of `u` with `t` substituted.

The evaluator `rc_eval` maps a term and an environment to a number. A type denotes a predicate on numbers: `RNat` is always true, and `RGround r q` holds of `x` when `J (rc_eval e r) (rc_eval e q) x`. So the only dependency is that a type can name two arithmetic expressions and assert that a table contains a row for their values. There are no functions, no recursion and no user-defined types.

What is proved:

| Theorem | Statement |
|---|---|
| `rc_substitution` | If `t` has type `A` in `G` and `s` is a well-typed substitution from `G` to `D`, then `t[s]` has type `A[s]` in `D`. |
| `rc_soundness` | If `t` has type `A` in `G` and `e` satisfies `G`, then `rc_eval e t` satisfies the predicate `A` denotes at `e`. |
| `rc_infer_exact`, `rc_unique_type` | The inference function returns `A` exactly when `t` has type `A`; types are unique. |
| `rc_checker_cites_admitted_fact` | If the checker accepts `t` at type `RGround r q` against a list of facts, then `(rc_eval e r, rc_eval e q, rc_eval e t)` is in the list. |
| `rc_step_preservation`, `rc_closed_progress` | A step preserves the type. A closed well-typed term is a value or steps. The step relation has five rules: `let`, unsealing, adding two numerals, and the two congruences for addition. |
| `rc_step_eval`, `rc_normalize_total` | A step does not change `rc_eval`. `rc_normalize` reaches a term with no next step. |
| `cv_step_preserves_type` | Preservation for an extension in which two types are interchangeable when their index terms agree as affine expressions ([hol/residentConversionScript.sml](hol/residentConversionScript.sml)). |

What runs: `rc_decide` (opcodes 17 and 19), instantiation and evaluation (18, 20), and requests built on them (21 to 23) are translated into `vat-worker`. The worker runs `rc_eval`, not the step relation; `rc_step_eval` is the link between them.

## 2. The function language (HOL4; runs in `function-worker`)

Source: [hol/conversionFunctionScript.sml](hol/conversionFunctionScript.sml) and the `conversionFunction*` theories.

`fc_term` is a simply typed lambda calculus with de Bruijn variables, typed abstraction, application, two base types (scripts and addresses), and five constructors for script and address values. Values are closures: a body with a list of values. Evaluation is a big-step relation `fc_eval`, and `fc_run` is the same evaluator with a fuel argument.

| Theorem | Statement |
|---|---|
| `fc_fundamental` | If `fc_infer G t = SOME A` and the environment is related to `G` by the logical relation, then `t` evaluates to some value `v`, and `v` is in the relation at `A`. The relation at an arrow type says: applied to a related argument, the closure body evaluates to a related value. |
| `fc_received_computes` | A value that passes the recursive type check `fc_value_type` is in the logical relation. This covers closures that arrive from outside. |
| `fc_checked_eventually` | For a checked environment and a typed term there is a fuel bound beyond which `fc_run` returns the value. |
| `fc_eval_deterministic` | Evaluation has at most one result. |
| `fce_fundamental` ([hol/conversionFunctionExtensionalScript.sml](hol/conversionFunctionExtensionalScript.sml)) | The binary version: a typed term evaluated in two related environments gives related values. |

This is the standard termination proof for the simply typed lambda calculus, carried out for a call-by-value language with closures. What runs: `function-worker` applies one checked closure to another with a fuel argument supplied by the host. `translated_cfe_typed_call` in [cake/conversionFunctionExecutionNativeScript.sml](cake/conversionFunctionExecutionNativeScript.sml) carries `fc_checked_eventually` up to the worker's reply: for well-typed inputs there is a depth beyond which the worker returns the packet.

## 3. Two small machines (HOL4; run in `vat-worker`)

**Conversion scripts** ([hol/conversionSourceScript.sml](hol/conversionSourceScript.sml), [hol/conversionSourceCodeScript.sml](hol/conversionSourceCodeScript.sml)). Source programs are `CSId`, an action, sequence, and a branch on a comparison. They compile to a list of instructions with guards and jumps. `csc_small_step_exact`: the compiled code reaches a terminal state with result `r` under the small-step relation exactly when the source evaluator returns `r`. `csw_compile_exact` ([hol/conversionScriptMachineScript.sml](hol/conversionScriptMachineScript.sml)) states the same for the function the worker runs (opcode 33).

**Instruction tables with yield** ([hol/openImageScript.sml](hol/openImageScript.sml), [cake/capsuleResumeExecutionScript.sml](cake/capsuleResumeExecutionScript.sml)). `cr_sem_split`, a local lemma: if a run of `n` steps ends in a yield at `pc` with tape `tape`, then a run of `n + m` steps from the start equals a run of `m` steps from `tape`. `ome_drive_simulates` ([hol/openMethodExecutionScript.sml](hol/openMethodExecutionScript.sml)): a table compiled from a set of methods computes what a direct interpreter of the methods computes, under a boundedness invariant. Opcode 27.

The tape is a list of numbers and the program is a table of numbers. Nothing here captures a heap, a closure or a stack.

## 4. From a HOL function to a reply

For `vat-worker` ([cake/vatTranslationScript.sml](cake/vatTranslationScript.sml)):

1. `worker_certificate`: `(LIST_TYPE NUM --> LIST_TYPE NUM) vat_wire vat_wire_v`. The CakeML closure value `vat_wire_v`, applied to the encoding of any list of numbers, evaluates under CakeML's source semantics to the encoding of `vat_wire` of that list. There is no precondition.
2. `kernel_declarations`: the extracted declaration list evaluates to an environment in which `vat_wire` names that closure.
3. `kernel_input_roundtrip`: the serialized declarations parse back to the same list under HOL's definition of the s-expression parser. `make translation` compares the serializer's output with `cake/kernel.sexp` byte for byte.
4. `worker_returns_exact` ([cake/requestMoveExecutionScript.sml](cake/requestMoveExecutionScript.sml)): the closure returns `out` on `ws` if and only if `vat_wire ws = out`.
5. `translated_move_observation_exact`: the instance for opcode 22 described in the README. Its right-hand side is a specification in terms of typing, normal forms and evaluation, and it holds for every input list.

Step 5 is the shape an adequacy theorem should have. About 390 other statements, in 90 theories under `cake/`, say what a worker's closure returns. Most have the form of step 4 composed with an unfolding of one opcode's definition, so their right-hand sides restate the decision function. Their theories are listed in section 4 of [ROOTS](ROOTS) and have not been read one by one ([OPEN.md](OPEN.md), O16).

The chain stops at the closure. Not covered: `cake/harness.cml` (reads numbers, calls the function, prints numbers), the basis library and its C FFI, the compiler release that produced `cake/generated/*.S.gz`, and the assembler and linker. CakeML's compiler-correctness theorem is not instantiated ([OPEN.md](OPEN.md), O5).

## 5. Normalization and type checking for simply typed terms (Agda; run by the type checker)

Source: [cubical/PureLambdaSyntax.agda](cubical/PureLambdaSyntax.agda) and the modules [cubical/PureLambda.agda](cubical/PureLambda.agda) re-exports.

Intrinsically typed terms over base types `key` and `ticket`, with functions and binary products. Conversion `_≈_` is the congruence generated by beta and eta for both type formers. Normal and neutral forms are separate datatypes.

| Theorem | Statement |
|---|---|
| `normalizes` | `t ≈ embed (nf t)`. |
| `nf-invariant` | `t ≈ u → nf t ≡ nf u`. |
| `readback-complete` | `nf t ≡ nf u → t ≈ u`. |
| `normal-stable` | `nf (embed a) ≡ a` for a normal form `a`. |
| `nfDiscrete` | Equality of normal forms is decidable. |
| `decide-conversion` | `Dec (t ≈ u)`, from the three lines above. |

This is normalization by evaluation with a Kripke logical relation, a known proof. It is complete and has no gaps.

**Dependent telescopes over these terms.** [cubical/GenerativeTelescope.agda](cubical/GenerativeTelescope.agda) adds type codes `name`, `reply k` (for a term `k` of type `key`), `pi` and `sigma`, with renaming and substitution on codes, telescopes, a formation judgment `Form`, a typing judgment `Has` on the simply typed terms, and a conversion rule that compares `reply k` and `reply l` by `k ≈ l`. [cubical/GenerativeNormalCheck.agda](cubical/GenerativeNormalCheck.agda) proves

```text
check : Valid T → Form T A → (n : Nf Γ a) → Dec (Has T A (embed n))
```

so typing of a normal form is decidable, and a rejection is a proof that no derivation exists. The supporting modules prove substitution for the judgment, uniqueness of the synthesized type of a neutral term up to conversion, and decidability of code conversion. The dependency is thin (types mention terms only through `reply`), terms that are not normal are not checked, and there is no evaluator for the dependent layer ([OPEN.md](OPEN.md), O1).

**How it is executed.** `calculus/generative_source.py` writes an Agda module in which a request is a closed term and `words` is a decoder applied to it, and runs Agda on that module. The decoder decides the typing of the request's four terms: `GenerativeWireRequest` calls `GenerativeAnnotatedRequest.At.receive`, a checker for annotated terms in the same telescope system, and `GenerativeRequestReceiver.receive`, which calls `check` and `nf`, is among the modules imported. Which of these a given example evaluates was not traced. Python reads the resulting list of numbers and sends it to `generativeFrameWorker`. Three examples and two command-line tools use this path. It is evaluation inside the type checker: nothing is compiled, and no theorem relates the numbers Agda prints to the HOL function that receives them ([OPEN.md](OPEN.md), O7).

**An intrinsic dependent syntax with no normalizer.** [cubical/ReflectedCalculus.agda](cubical/ReflectedCalculus.agda) defines contexts, types, substitutions and terms mutually, with types indexed by contexts and terms by types, and with the conversion equations as path constructors. It is a definition. No normalization or decidability result exists for it.

## 6. The meaning-indexed development (Agda; does not run)

[cubical/DependentSyntax.agda](cubical/DependentSyntax.agda) declares

```text
data Tm : (G : Type ℓ) → (A : Fam G) → Section A → Type (ℓ-suc ℓ)
meaning {u = u} _ = u
```

A context is an Agda type, a type is a family over it, and a term carries, as an index, the Agda function it denotes. A term can contain an arbitrary function `ℕ → Bool`, so these terms have no decidable equality and there is nothing to normalize. `NormalizationOmniscience.agda` proves that a normalizer for them would decide a property of every Boolean sequence; that is a fact about this encoding.

[cubical/ResidentLanguage.agda](cubical/ResidentLanguage.agda) defines trees over these terms with three nodes: return a value, branch on a Boolean, and make a request whose reply type depends on the request. This is the free monad on an indexed container. Its theorems are the standard ones for that structure:

| Name here | What it is |
|---|---|
| `run-adequacy`, `stop-adequacy`, `result-adequacy` | `Run b` and `Play (denote b)` are defined by the same recursion on `b`; the equivalence between them is the identity on each component. |
| `resume-adequacy` | A path through `t >>= k` is a path through `t` followed by a path through `k` at the leaf reached. |
| `graft-assoc` | Associativity of `>>=`. |
| `two-landings` (`ResidentReconstruction.agda`) | Transport along a composite path is the composite of the transports. |
| `displayed-source-initial`, `sections-contractible` (`SourceInitiality.agda`, `ProtocolInitiality.agda`) | A function out of an inductive type that satisfies the fold equations is equal to the fold. |
| `joint-initial`, `language-initial` (`LanguageInitiality.agda`) | A Σ-type of two contractible types is contractible. The proof term is `isContrΣ` applied to the two hypotheses. |
| `demand-paths` (`SourceEquations.agda`) | A path between two applications of a constructor is a tuple of paths between the arguments. |

The modules on growth, universes, cell signatures and live interaction build on this. Their headline statements are the dependent universal property of a pushout, the fact that the double cover of the circle has no section, the description of an infinite sequence by its finite prefixes, the eliminator of a higher inductive type, and a diagonal argument. Each is correct. [LEDGER.md](LEDGER.md) gives the statement and location of each.

## 7. Building

Pins and commands are in the [README](README.md#check-it). The build of the tree at `1392cbf` and the check of this branch are recorded in [records/BUILD.md](records/BUILD.md).
