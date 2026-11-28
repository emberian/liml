Theory scopedOperationReceipts
Ancestors scopedOperationDispatch scopedOperationProgram residentExpr residentSource list option pair arithmetic

(* Reattaching a return to its binder preserves the exact segment selected
   from this invocation, even after later invocations append further rows. *)
Triviality sor_offset:
  oEL (LENGTH prefix + j) (prefix ++ body ++ suffix) = oEL j (body ++ suffix)
Proof simp[oEL_THM,EL_APPEND_EQN] >> rw[] >> simp[EL_APPEND_EQN]
QED
Theorem sor_indexed:
  j < LENGTH body ==>
  so_gather (past ++ body ++ suffix)
    [so_bind_selector d (LENGTH past) (LENGTH body) (SOPending d (SOME j))] = SOME [EL j body]
Proof simp[so_bind_selector_def,so_gather_def,sor_offset,oEL_THM,EL_APPEND_EQN]
QED
Theorem sor_returned:
  so_gather (past ++ (nested ++ [row]) ++ suffix)
    [so_bind_selector d (LENGTH past) (LENGTH (nested ++ [row])) (SOPending d NONE)] = SOME [row]
Proof simp[so_bind_selector_def,so_gather_def,oEL_THM,EL_APPEND_EQN]
QED
Theorem sor_outside:
  LENGTH body <= j ==>
  so_gather rows [so_bind_selector d base (LENGTH body) (SOPending d (SOME j))] = NONE
Proof simp[so_bind_selector_def,so_gather_def]
QED
Theorem sor_independent_binders:
  i <> j ==> so_bind_selector i start size (SOPending j which) = SOPending j which
Proof simp[so_bind_selector_def]
QED
Triviality sor_index_after_cells:
  !prefix rest i. safe_index (MAP so_cell prefix ++ rest) (LENGTH prefix + i) = safe_index rest i
Proof Induct >> simp[safe_index_def,ADD_CLAUSES] >> metis_tac[ADD_COMM]
QED
Definition sor_fields_def:
  sor_fields = MAP (SOEvidence 0) [0;1;2;3;4;5;6;7]
End
Theorem sor_complete_row:
  so_terms cells [[a;b;c;d;e;f;g;h]] sor_fields = SOME [a;b;c;d;e;f;g;h]
Proof
  simp[sor_fields_def,so_terms_def,so_lower_def,so_env_def,interpret_def,read_field_def,
       safe_index_def,SIMP_RULE (srw_ss()) [] (Q.SPECL [`cells`,`rows`,`0`] sor_index_after_cells)]
QED
Theorem sor_handler_return_at_binder:
  sod_open route cut stack caller links alias A B arg b h past q out /\
  sod_home route admit now publication stack caller b answer q nested row back ==>
  so_read so_terms cells (past ++ (nested ++ [row]) ++ later)
    (so_bind_expression 0 (LENGTH past) (LENGTH (nested ++ [row]))
        (SOSelect 0 [SOPending 0 NONE] sor_fields)) = SOME (sod_question caller (cut.serial caller) b arg ++ [answer])
Proof
  strip_tac >>
  `q = sod_question caller (cut.serial caller) b arg /\ row = q ++ [answer]` by fs[sod_open_def,sod_home_def] >>
  `so_gather (past ++ (nested ++ [row]) ++ later)
     [so_bind_selector 0 (LENGTH past) (LENGTH (nested ++ [row])) (SOPending 0 NONE)] = SOME [row]` by irule sor_returned >>
  fs[so_bind_expression_def,so_read_def] >>
  Cases_on `caller` >> Cases_on `b` >> PairCases_on `p` >> gvs[sod_question_def,sor_complete_row]
QED
