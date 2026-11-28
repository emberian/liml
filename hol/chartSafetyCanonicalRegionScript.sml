Theory chartSafetyCanonicalRegion
Ancestors chartSafetyRegion chartSafetyGame chartSafetyRank chartSafetyFixpoint chartSafetyArena list rich_list option pred_set arithmetic pair

Triviality cgr_fst_mem:
  MEM i (MAP FST (cg_assign f keys)) <=> MEM i keys /\ IS_SOME (f i)
Proof simp[MEM_MAP,EXISTS_PROD,cg_assign_mem,IS_SOME_EXISTS] >> metis_tac[]
QED
Triviality cgr_distinct:
  !keys. ALL_DISTINCT keys ==> ALL_DISTINCT (MAP FST (cg_assign f keys))
Proof
  Induct >> simp[cg_assign_def] >> gen_tac >> Cases_on `f h` >>
  simp[cg_assign_def,cgr_fst_mem] >> metis_tac[]
QED
Triviality cgr_round_bound:
  MEM s (cs_round arena n) ==> s < LENGTH arena
Proof
  Cases_on `n` >> simp[cs_round_def,MEM_COUNT_LIST,cs_step_member]
QED
Triviality cgr_solve_distinct:
  ALL_DISTINCT (cs_solve arena)
Proof
  once_rewrite_tac[GSYM cs_solve_fixed] >>
  simp[cs_step_def,FILTER_ALL_DISTINCT,all_distinct_count_list]
QED

Theorem cgr_trial:
  n < LENGTH arena ==>
  (MEM s (cgc_trial (LENGTH arena)
    (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena))) (SUC n)) <=>
   MEM s (cs_round arena n))
Proof
  simp[cgc_trial_mem,cg_assign_mem,MEM_COUNT_LIST] >> strip_tac >>
  `n <= LENGTH arena` by decide_tac >>
  metis_tac[cs_rank_by_round,cgr_round_bound,NOT_LESS,LESS_EQ_IFF_LESS_SUC]
QED

Triviality cgr_trial_bad:
  n < LENGTH arena /\ ~cs_accept (cs_round arena n) node ==>
  ~cs_accept (cgc_trial (LENGTH arena)
    (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena))) (SUC n)) node
Proof
  strip_tac >>
  `set (cgc_trial (LENGTH arena)
        (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena))) (SUC n))
    SUBSET set (cs_round arena n)` by
    (simp[SUBSET_DEF] >> metis_tac[cgr_trial]) >>
  metis_tac[cs_accept_mono]
QED

Theorem cgr_refutes:
  cgc_refutes arena (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena)))
Proof
  simp[cgc_refutes_def,EVERY_MEM,FORALL_PROD,cg_assign_mem,MEM_COUNT_LIST] >>
  qx_genl_tac [`i`,`r`] >> strip_tac >> Cases_on `r`
  >- gvs[cs_rank_zero,NOT_LESS_EQUAL] >>
  drule cs_rank_suc >> strip_tac >> simp[cg_nth_el] >>
  irule cgr_trial_bad >> simp[] >> decide_tac
QED

Theorem cgr_partition:
  cgc_partition (LENGTH arena) (cs_solve arena)
    (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena)))
Proof
  simp[cgc_partition_def,ALL_DISTINCT_APPEND,cgr_solve_distinct,cgr_distinct,
       all_distinct_count_list,cgr_fst_mem,EVERY_MEM,MEM_MAP,MEM_COUNT_LIST,IS_SOME_EXISTS,
       EXISTS_PROD,cg_assign_mem] >>
  metis_tac[cs_solve_member,cs_rank_none,option_CASES,optionTheory.NOT_NONE_SOME]
QED

Theorem cgr_region:
  cgc_region arena (cs_solve arena) (cg_assign (cs_rank arena) (COUNT_LIST (LENGTH arena)))
Proof
  simp[cgc_region_def,cgr_refutes,cgr_partition,EVERY_MEM] >>
  metis_tac[cs_solve_member,cg_nth_el]
QED
