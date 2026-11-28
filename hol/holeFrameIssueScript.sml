Theory holeFrameIssue
Ancestors holeEffect holeFrameSchedule holeFrameExample holeFrame list arithmetic

(* Fix a completion with an admitted warrant as the reference. A completion
   whose warrant lacks evidence gives an exact boundary on what can issue. *)
Definition hfi_counter_def:
  hfi_counter n = if n <= 1 then NONE else SOME 21n
End

Theorem hfi_first_receipt:
  !w. TAKE 1 (hfs_trace w) = [(HFIncoming,[31;31])]
Proof gen_tac >> strip_assume_tac (SPEC_ALL hfs_first) >> simp[]
QED

Theorem hfi_counter_cert:
  he_oracle (λw. T) hfs_trace 20 hfi_counter
Proof
  simp[he_oracle_def,hfs_blocked_saved] >> rpt strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2` by decide_tac >> gvs[hfi_counter_def,hfi_first_receipt]
  >- (qexists_tac `21` >> simp[hfs_blocked_saved]) >> gvs[hfs_blocked_saved]
QED

Theorem hfi_issue:
  he_prefix hfi_counter (hfs_trace 20) = [(HFIncoming,[31;31])] /\
  he_next 1 (hfs_trace 20) = SOME (HFDispatch,[7;0;0;7;20;20]) /\
  he_next 1 (hfs_trace 21) = NONE
Proof simp[hfs_blocked_saved,he_prefix_def,he_next_def] >> EVAL_TAC
QED

(* Receipts can drive an arbitrary consumer. The concrete resident can issue
   the incoming projection before the warrant is filled and then run exactly
   its completion-dependent remainder. The full trace order is preserved. *)
Theorem hfi_issue_then_continue:
  !w. FOLDL consume initial (hfs_trace w) =
    FOLDL consume (consume initial (HFIncoming,[31;31])) (DROP 1 (hfs_trace w))
Proof
  gen_tac >> strip_assume_tac (SPEC_ALL hfs_first) >> simp[]
QED

Theorem hfi_maximal:
  (!w. ?rest. hfs_trace w = proposed ++ rest) ==>
  ?rest. [(HFIncoming,[31;31])] = proposed ++ rest
Proof
  strip_tac >> first_x_assum (qspec_then `21` mp_tac) >> simp[hfs_blocked_saved]
QED
