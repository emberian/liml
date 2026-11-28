Theory chartSafetyTablePlay
Ancestors chartSafetyCertificate chartSafetyRegion chartSafetyGame chartSafetyArena
  chartSafetyFixpoint chartSafetyPlay list rich_list pair option arithmetic alist

(* Read the selected physical slot and its adversarial successors directly
   from the original menu. Returning the whole entry matches the play API. *)
Definition cgt_controller_def:
  cgt_controller states rows (past:num list) s =
    OPTION_MAP (λa. (a,cg_targets (cg_nth (CGMove F [])
      (cg_moves (cg_nth (CGNode 0 F []) states s)) a))) (ALOOKUP rows s)
End

Triviality cgt_menu_subset:
  s < LENGTH states /\ cg_reduce_at states charts s = CSAct entries /\
  MEM (a,xs) entries ==> MEM (a,xs) (cg_available (cg_moves (EL s states)))
Proof
  strip_tac >> Cases_on `EL s states` >> Cases_on `b` >> Cases_on `n = 0` >>
  Cases_on `n = 1` >> Cases_on `n = 2` >>
  gvs[cg_reduce_at_def,oEL_THM,cg_moves_def,MEM_FILTER]
QED

Theorem cgt_read_entry:
  s < LENGTH states /\ cg_reduce_at states charts s = CSAct entries /\
  MEM (a,xs) entries /\ ALOOKUP rows s = SOME a ==>
    cgt_controller states rows past s = SOME (a,xs)
Proof
  strip_tac >> drule_all cgt_menu_subset >> simp[cg_available_mem] >>
  strip_tac >> simp[cgt_controller_def,cg_nth_el]
QED

Triviality cgt_winning_node:
  cgc_verify states charts win rows ranks /\ MEM s win ==>
    s < LENGTH states /\ cs_accept win (cg_reduce_at states charts s)
Proof
  simp[cgc_verify_def,cgc_region_def,cgc_partition_def,EVERY_MEM,MEM_APPEND] >>
  rpt strip_tac >> metis_tac[cg_nth_el,cg_reduce_el,cg_reduce_length]
QED

Theorem cgt_moves_closed:
  cgc_verify states charts win rows ranks /\ MEM s win ==>
  cs_guard win (cs_moves (cg_reduce states charts) (cgt_controller states rows) past s)
Proof
  strip_tac >> drule_all cgt_winning_node >> strip_tac >>
  simp[cs_moves_def,cg_reduce_el] >> Cases_on `cg_reduce_at states charts s` >>
  gvs[cs_accept_def,cs_node_moves_def,cs_guard_def] >>
  drule_all cgc_verify_resident_move >> strip_tac >>
  `cgt_controller states rows past s = SOME (a,xs)` by metis_tac[cgt_read_entry] >>
  simp[] >> gvs[cs_guard_def]
QED

Triviality cgt_next:
  cgc_verify states charts win rows ranks /\ MEM s win /\
  MEM j (cs_moves (cg_reduce states charts) (cgt_controller states rows) past s) ==>
  MEM j win
Proof
  strip_tac >>
  `cs_guard win (cs_moves (cg_reduce states charts) (cgt_controller states rows) past s)`
    by metis_tac[cgt_moves_closed] >>
  fs[cs_guard_def,EVERY_MEM]
QED

Theorem cgt_prefix_region:
  cgc_verify states charts win rows ranks /\ MEM root win ==>
  !past s. cs_prefix (cg_reduce states charts) (cgt_controller states rows) root past s ==>
           EVERY (λj. MEM j win) (s::past)
Proof
  strip_tac >> ho_match_mp_tac cs_prefix_ind >> simp[] >>
  metis_tac[cgt_next]
QED

Theorem cgt_table_live:
  cgc_verify states charts win rows ranks /\ MEM root win ==>
  cs_live (cg_reduce states charts) (cgt_controller states rows) root
Proof
  rw[cs_live_def] >> imp_res_tac cgt_prefix_region >> fs[] >>
  metis_tac[cgt_moves_closed,cs_guard_def]
QED

Theorem cgt_streams:
  cgc_verify states charts win rows ranks /\ MEM root win /\
  cs_prefix (cg_reduce states charts) (cgt_controller states rows) root past s ==>
  (?visit. cs_infinite (cg_reduce states charts) (cgt_controller states rows) past s visit) /\
  (!visit n. cs_infinite (cg_reduce states charts) (cgt_controller states rows) past s visit ==>
      MEM (visit n) win /\ visit n < LENGTH states /\
      cg_reduce_at states charts (visit n) <> CSLoss)
Proof
  strip_tac >> drule_all cgt_table_live >> strip_tac >> conj_tac
  >- metis_tac[cs_infinite_extension] >>
  rpt strip_tac >>
  `cs_prefix (cg_reduce states charts) (cgt_controller states rows) root
      (cs_past past visit n) (visit n)` by metis_tac[cs_infinite_prefix] >>
  imp_res_tac cgt_prefix_region >> fs[] >>
  metis_tac[cs_live_prefix_safe,cg_reduce_el,cg_reduce_length]
QED
