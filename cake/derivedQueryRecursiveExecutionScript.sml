Theory derivedQueryRecursiveExecution
Ancestors
  derivedQueryExecution derivedQueryQualification derivedQueryRanked derivedQueryFixedPoint
  derivedQueryLexical scopedOperationProgram scopedOperationExecution list pair

(* The deployed opcode-8 word worker gives the same lexical root and every
   resumed state inside every stage, including a call on a returned proof. *)
Theorem dqre_entry:
  dqq_entry soe_terms methods = dqq_entry so_terms methods
Proof
  rw[FUN_EQ_THM] >> PairCases_on `x` >>
  simp[dqq_entry_def,soe_program_exact,GSYM so_run_def]
QED

Theorem dqre_stage:
  dqr_lookup (dqq_panels soe_terms prim facts methods pub n i) i =
    dq_stage (dqr_equations (prim o FST) facts (λq. dql_step so_terms)
        (dqq_entry so_terms methods) pub (dqq_budget methods)) n
Proof simp[dqq_compiled_network,dqe_step,dqre_entry,dqr_lower_stage]
QED

Theorem dqre_finite_native_witness:
  dq_fix (dqr_equations (prim o FST) facts (λq. dql_step so_terms)
      (dqq_entry so_terms methods) pub (dqq_budget methods)) q = SOME a <=>
    ?n. dqr_lookup (dqq_panels soe_terms prim facts methods pub n 0) 0 q = SOME a
Proof simp[dqre_stage,dqr_semantics,dq_finite_unfolding]
QED
