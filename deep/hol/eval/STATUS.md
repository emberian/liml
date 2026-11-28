# Eval at the interaction-tree level: status

Built against HOL4 `a9846ebe`, CakeML `ed31510b`, including upstream `backend_itreeProofTheory`. No `cheat`; every
theorem below carries only the `DISK_THM` tag. Directories: `hol/eval` (source semantics only) and `hol/evalc`
(needs the backend proofs).

| item | where | state |
|---|---|---|
| E1 continuity of `evaluate` / `evaluate_match` / `evaluate_decs` in a list oracle, through Eval | `oracleContinuity.evaluate_lext`, `evaluate_decs_lext` | **proved** |
| what a list-oracle run consumes | `oracleConsumed.lorc_consumed`, `evaluate_decs_lorc_consumed` | **proved** |
| an FFI error with the list exhausted is starvation | `oracleSpec.evaluate_fin`, `epwc_fin` | **proved** |
| E1(b) truncation | `oracleConsumed.evaluate_decs_truncate_goal_def` | goal, not needed by anything below. The plan's statement was false (see below) |
| E2 `semantics_prog` unchanged by unreached replies | `oracleSemantics.semantics_prog_lext` | **proved** |
| E2 starved run, appended entry refuses the call | `oracleSemantics.semantics_prog_starved_refuse` | **proved** |
| E2 starved run, appended entry answers the call | `oracleSpec.semantics_prog_starved_answer` | **proved** |
| E3 the tree `itree_of_sem` and its three-clause characterisation, any `eval_state` | `oracleItree.itree_of_sem_def`, `oracleSpec.itree_of_sem_spec` | **proved** |
| E4 agreement with upstream `itree_of` when `eval_state = NONE` | `evalItree.itree_of_sem_agrees` | **proved** |
| E5 `prune` for a compiled program with Eval | `evalItree.tree_spec_IMP_prune`, `evalFinal.oracle_IMP_itree_preservation_eval`, `itree_compile_correct_eval`, `itree_compile_correct_eval_not_Fail` | **proved** |
| safety bridge | `evalFinal.safe_itree_IMP_not_Fail`, `evalItree.not_Fail_IMP_safe_itree` | **proved** |
| T1 with Eval | `evalFinal.resume_by_replay_eval`, `migration_prunes_source_eval`; `resumeReplayEval.resume_image_is_log` | **proved** |

## How E3 goes

`path st env prog rs io`: the replies `rs` are asked for one after the other (each run on a proper prefix starves at
a call that the next reply answers with the right length), producing events `io`. On a path the behaviour of the
program on exactly `rs` is one of four (`path_behaviour`): it terminates, fails, diverges with exactly the events
`io`, or starves at a call. The lower bound on events is E2's answered-call clause; the upper bound is "one reply
per event" plus `evaluate_fin`. `node_spec3` is then an induction on the remaining oracle list: a settled
behaviour is unchanged by further entries (`semantics_prog_lext`); a starved one is refused or answered by the
next entry, and an answer moves to the child node with one more event (`spec3_answer`, which also moves the least
upper bound of the diverging traces across the first event).

`tree_spec_IMP_prune` is upstream's proof of `oracle_IMP_itree_preservation` factored over any source tree with
the three clauses and `ffi_invariant`; upstream's own statement is re-derived from it
(`oracle_IMP_itree_preservation_again`), so nothing was weakened in the transfer.

## What CakeML's semantics made false

- **Truncation as planned.** "A run from `l1 ++ l2` that leaves `l2` unconsumed is the run from `l1`" fails when the
  run ends in an FFI error. `call_FFI` does not consume the oracle entry on `Oracle_final` (an `INL` entry) nor on a
  reply of the wrong length (`FFI_failed`), so the run from `l1` starves with `FFI_diverged` while the run from
  `l1 ++ [INL out]` ends with `out`, both leaving the tail untouched. The corrected statement excludes
  `Rffi_error` results.
- **Starvation needs three cases, not two.** Because of the same non-consumption, "the oracle ran out" is extended
  by an entry that *refuses* the call (`INL out`, or a wrong-length reply giving `FFI_failed`, or nothing giving
  `FFI_diverged`), which leaves the final state identical and only changes the outcome, or by one that *answers*
  it. `refusal_def` names the split.
- **`ExtCall «»`** is a no-op that neither consults the oracle nor records an event; it needed its own case in
  `call_FFI_lext` and is why "one reply per event" (`lorc_consumed`) is stated about events, not about FFI calls.
- **`FFI_diverged` does not by itself mean starved**: an `INL FFI_diverged` entry produces the same result. The
  theorems say "starved" as `s'.ffi.ffi_state = []`, not by the outcome.
- **No state for the image.** With `eval_state = NONE` a residual is `interp` of a small-step state. With Eval the
  residual is `sem_node st env prog rs`: the program run again from the start on the replies so far. It is the
  right tree (the three clauses, and agreement with upstream) but it is not a snapshot.
- Eval itself caused no difficulty in the induction: `do_eval` does not touch the FFI, and the Eval case goes
  through the `evaluate_decs` hypothesis like any other sub-evaluation.
