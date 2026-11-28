Theory chartSafetyPolicyDomain
Ancestors chartSafetyWinning chartSafetyPolicyLookup chartSafetyChoice chartSafetyInvariant
  chartSafetyArena chartSafetyGame chartSafetyFixpoint list rich_list option alist arithmetic pair

Triviality cgl_pick_kind:
  cg_wellformed states charts /\ cs_pick (cg_reduce states charts) region r = SOME (b,ys) ==>
    cg_kind (EL r states) = 3
Proof
  strip_tac >>
  `r < LENGTH (cg_reduce states charts)` by metis_tac[cs_pick_safe] >>
  `r < LENGTH states` by metis_tac[cg_reduce_length] >>
  `MEM (EL r states) states` by metis_tac[MEM_EL] >>
  `cg_node_ok (LENGTH states) (EL r states)` by fs[cg_wellformed_def,EVERY_MEM] >>
  `cg_kind (EL r states) < 4` by fs[cg_node_ok_def] >>
  Cases_on `EL r states` >> rename1 `EL r states = CGNode k safe moves` >>
  gvs[cg_kind_def,cs_pick_def,cg_reduce_at_def,cg_reduce_el,oEL_THM] >>
  Cases_on `safe` >> Cases_on `k = 0` >> Cases_on `k = 1` >> Cases_on `k = 2` >>
  gvs[] >> decide_tac
QED

Theorem cgl_chosen_root:
  cg_wellformed states charts /\ cg_choose states charts region s = SOME a ==>
    MEM s region /\ cg_kind (EL (cg_root states charts s) states) = 3
Proof
  Cases_on `MEM s region` >> simp[cg_choose_def,cg_choose_in_def] >>
  Cases_on `cs_pick (cg_reduce states charts) region (cg_root states charts s)` >>
  simp[] >> PairCases_on `x` >> simp[] >> metis_tac[cgl_pick_kind]
QED

(* The published table has an entry exactly where the winning resident
   must supply an action. All environment and terminal states are omitted. *)
Theorem cgl_exact_domain:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
  (IS_SOME (ALOOKUP rows s) <=> MEM s winning /\ cg_kind (EL s states) = 3)
Proof
  strip_tac >> drule cgl_checked_lookup >> strip_tac >> simp[] >>
  `cg_wellformed states charts /\ winning = cgw_region states charts`
     by metis_tac[cg_solution_exact,cgw_region_def] >>
  eq_tac >> simp[IS_SOME_EXISTS] >> strip_tac
  >- (drule_all cgl_chosen_root >> strip_tac >>
      `s < LENGTH states` by metis_tac[cgw_member] >>
      metis_tac[cgc_root_path,csi_state_path])
  >> metis_tac[cgw_choose_good]
QED

Theorem cgl_exact_keys:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    MAP FST rows = FILTER (λs. MEM s winning /\ cg_kind (EL s states) = 3)
                          (COUNT_LIST (LENGTH states))
Proof
  strip_tac >> drule cgl_checked_keys >> strip_tac >> simp[] >>
  simp[FILTER_EQ] >> metis_tac[cgl_exact_domain,cgl_checked_lookup]
QED

Theorem cgl_key_bounds:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    ALL_DISTINCT (MAP FST rows) /\ EVERY (λe. FST e < LENGTH states) rows
Proof
  strip_tac >> drule cgl_checked_keys >> strip_tac >> simp[FILTER_ALL_DISTINCT,all_distinct_count_list] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (FST e) (MAP FST rows)` by
    (pure_rewrite_tac[MEM_MAP] >> qexists_tac `e` >> simp[]) >>
  gvs[MEM_FILTER,MEM_COUNT_LIST]
QED
