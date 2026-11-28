Theory chartSafetyPolicyLookup
Ancestors chartSafetyGame chartSafetyArena chartSafetyFixpoint list rich_list option alist pair arithmetic

Theorem cgl_assign_lookup:
  !keys. ALOOKUP (cg_assign f keys) k = if MEM k keys then f k else NONE
Proof
  Induct >> simp[cg_assign_def] >> gen_tac >>
  Cases_on `f h` >> Cases_on `k = h` >> gvs[cg_assign_def]
QED

Theorem cgl_assign_keys:
  !keys. MAP FST (cg_assign f keys) = FILTER (λs. IS_SOME (f s)) keys
Proof Induct >> simp[cg_assign_def] >> gen_tac >> Cases_on `f h` >> simp[cg_assign_def]
QED

Theorem cgl_selected_in_region:
  cg_choose states charts region s = SOME a ==> MEM s region
Proof
  Cases_on `MEM s region` >> simp[cg_choose_def,cg_choose_in_def]
QED

(* A lookup on the returned association list agrees everywhere with the
   transported policy, including state indices outside the input table. *)
Theorem cgl_checked_lookup:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    ALOOKUP rows = cg_choose states charts winning
Proof
  simp[cg_solution_exact] >> strip_tac >> gvs[] >>
  simp[FUN_EQ_THM,cg_policy_def,cgl_assign_lookup,MEM_COUNT_LIST] >> gen_tac >>
  Cases_on `x < LENGTH states` >> simp[] >>
  Cases_on `cg_choose states charts (cs_solve (cg_reduce states charts)) x` >> simp[] >>
  metis_tac[cgl_selected_in_region,cs_solve_member,cg_reduce_length]
QED

Theorem cgl_checked_keys:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    MAP FST rows = FILTER (λs. IS_SOME (cg_choose states charts winning s))
                          (COUNT_LIST (LENGTH states))
Proof simp[cg_solution_exact,cg_policy_def,cgl_assign_keys] >> metis_tac[]
QED

