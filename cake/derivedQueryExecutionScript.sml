Theory derivedQueryExecution
Ancestors
  derivedQueryLexical derivedQueryRepair derivedQueryRenewal frontierReplay
  scopedOperationExecution scopedOperationProgram list sum option pair

(* soe_terms invokes the released scalar worker on the lexical bank. The
   key, the two declared types and the full source residual all cross this
   equality; a receiving environment can change after any completed call. *)
Theorem dqe_step:
  dql_step soe_terms = dql_step so_terms
Proof
  rw[FUN_EQ_THM] >> Cases_on `x` >> simp[dql_step_def] >>
  IF_CASES_TAC >> simp[FUN_EQ_THM] >>
  rw[] >> metis_tac[soe_program_exact,so_run_def,EVERY_DEF]
QED

Theorem dqe_repair:
  EVERY (λr. LENGTH r = 8) rows /\
  dq_links (dql_step so_terms) (so_run cells rows [] p) cs ==>
    dq_repair (dql_step soe_terms) db (so_run_with soe_terms cells rows [] p) n cs =
    af_walk (dql_step so_terms) db n (so_run cells rows [] p)
Proof simp[soe_program_exact,dqe_step,dq_repair_fresh]
QED

Theorem dqe_reopen:
  EVERY (λr. LENGTH r = 8) rows /\
  dq_links (dql_step so_terms) (so_run cells rows [] p) cs /\
  dq_repair (dql_step soe_terms) db (so_run_with soe_terms cells rows [] p) n cs = (t,v) ==>
    so_run cells rows (dql_answers t) p = v /\ af_valid db t
Proof
  strip_tac >>
  `so_run_with soe_terms cells rows [] p = so_run cells rows [] p` by simp[soe_program_exact] >>
  `dq_links (dql_step soe_terms) (so_run_with soe_terms cells rows [] p) cs` by simp[dqe_step] >>
  drule_all dql_repaired_source >> simp[soe_program_exact,dql_answers_def,EVERY_MAP,EVERY_MEM,FORALL_PROD]
QED

Theorem dqe_renew:
  EVERY (λr. LENGTH r = 8) rows /\
  dq_links (dql_step so_terms) (so_run cells rows [] p) cs ==>
    dq_renew (dql_step soe_terms) db n (so_run_with soe_terms cells rows [] p) cs =
    dq_record (dql_step so_terms) db n (so_run cells rows [] p)
Proof simp[soe_program_exact,dqe_step,dq_renew_exact]
QED
