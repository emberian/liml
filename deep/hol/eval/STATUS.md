# Eval at the interaction-tree level: status

Built on hbox (`~/lanes/liml-deep/work/deep/hol/eval`) against HOL4 `a9846ebe`, CakeML `ed31510b`.
All four theories build against the real upstream theories (`semantics/proofs`, `semantics/alt_semantics/proofs`).
Nothing here has been built against `backend_itreeProofTheory` (the `itree` stage was still building).
No `cheat`. A statement that is not proved is a `*_goal_def` definition.

| item | where | state |
|---|---|---|
| E1 continuity of `evaluate` / `evaluate_match` / `evaluate_decs` in a list oracle, through Eval | `oracleContinuityTheory.evaluate_lext`, `evaluate_decs_lext` | **proved** |
| what a list-oracle run consumes | `oracleConsumedTheory.lorc_consumed`, `evaluate_decs_lorc_consumed` | **proved** |
| E1(b) truncation | `oracleConsumedTheory.evaluate_decs_truncate_goal_def` | goal. The plan's statement was false (see below); the corrected one is stated, proof unfinished (event counting from the two theorems above) |
| E2 `semantics_prog` unchanged by unreached replies (Terminate, Diverge + lub, Fail) | `oracleSemanticsTheory.semantics_prog_lext` | **proved** |
| E2 starved run, appended entry refuses the call | `oracleSemanticsTheory.semantics_prog_starved_refuse` | **proved** |
| E2 starved run, appended entry answers the call | `semantics_prog_starved_answer_goal_def` | goal. Needs `epwc_starved` (proved) + `evaluate_decs_ffi_mono_clock`, `evaluate_decs_add_to_clock`, upper-bound half of `lprefix_lub` |
| E3 tree `itree_of_sem` (definition, `probe_thm`) | `oracleItreeTheory` | defined |
| E3 three-clause characterisation | `itree_of_sem_spec_goal_def` | goal. Induction on the oracle list using E2; needs the answered-call goal, and an on-path invariant (a diverging probe has consumed every reply, so its trace is the finite event list) |
| E4 agreement with upstream `itree_of` when `eval_state = NONE` | `itree_of_sem_agrees_goal_def` | goal. Follows from E3 + upstream `itree_semantics` by the uniqueness argument of `trace_rel_IMP_bisimilar_up_to_oom` |
| E5 `prune … (itree_of_sem (add_eval_state ev s0) env prog) (machine_sem_itree (mc,ms))`, then `resume_by_replay_eval` by `resume_by_replay_gen` | not written | blocked on E3 and on the `itree` stage. Upstream's proof of `oracle_IMP_itree_preservation` uses the source tree only through the three clauses and `ffi_invariant`, so it should transfer once E3 holds |

`lorc` is `list_oracle` and `lffi` is `make_ffi` of `backend_itreeProofTheory`, restated so E1-E3 need only the source semantics;
the two equations (`lorc = list_oracle`, `lffi = make_ffi`) are one `rw[FUN_EQ_THM]` each once that theory is built.

## What CakeML's semantics made false

- **Truncation as planned.** "A run from `l1 ++ l2` that leaves `l2` unconsumed is the run from `l1`" fails when the run ends in an FFI
  error. `call_FFI` does not consume the oracle entry on `Oracle_final` (an `INL` entry) nor on a reply of the wrong length
  (`FFI_failed`), so the run from `l1` starves with `FFI_diverged` while the run from `l1 ++ [INL out]` ends with `out`, both leaving
  the tail untouched. The corrected statement excludes `Rffi_error` results.
- **Starvation needs three cases, not two.** Because of the same non-consumption, "the oracle ran out" is extended by an entry that
  *refuses* the call (`INL out`, or a wrong-length reply giving `FFI_failed`, or nothing giving `FFI_diverged`), which leaves the
  final state identical and only changes the outcome, or by one that *answers* it. `refusal_def` names the split.
- **`ExtCall «»`** is a no-op that neither consults the oracle nor records an event; it needed its own case in `call_FFI_lext` and is
  why "one reply per event" (`lorc_consumed`) is stated about events, not about FFI calls.
- **`FFI_diverged` does not by itself mean starved**: an `INL FFI_diverged` entry produces the same result. The theorems therefore
  say "starved" as `s'.ffi.ffi_state = []`, not by the outcome.
- Eval itself caused no difficulty at this level: `do_eval` does not touch the FFI, and the Eval case of the induction goes through
  the `evaluate_decs` hypothesis like any other sub-evaluation.
