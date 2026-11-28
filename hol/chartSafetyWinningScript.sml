Theory chartSafetyWinning
Ancestors chartSafetyChoice chartSafetyMenu chartSafetyPolicyLookup alist chartSafetyInvariant chartSafetyPolicyBound
  chartSafetyChartStabilizer chartSafetyGame chartSafetyArena chartSafetyOrbit
  chartSafetyFixpoint chartSafetySection relation list rich_list option arithmetic pair

Definition cgw_region_def:
  cgw_region states charts = cs_solve (cg_reduce states charts)
End

Theorem cgw_member:
  MEM s (cgw_region states charts) <=>
    s < LENGTH states /\ cs_accept (cgw_region states charts) (cg_reduce_at states charts s)
Proof
  rewrite_tac[cgw_region_def] >> once_rewrite_tac[cs_solve_member] >>
  metis_tac[cg_reduce_length,cg_reduce_el]
QED

Triviality cgw_seed:
  cg_wellformed states charts /\ MEM s (cgw_region states charts) /\
  cg_kind (EL s states) = 3 /\ r = cg_root states charts s ==>
    ?b ys. cs_pick (cg_reduce states charts) (cgw_region states charts) r = SOME (b,ys)
Proof
  strip_tac >>
  `s < LENGTH states` by metis_tac[cgw_member] >>
  `RTC (cso_step (cg_states charts)) r s` by metis_tac[cgc_root_path] >>
  rewrite_tac[cgw_region_def] >> irule cgm_seed_exists >> metis_tac[csi_state_path,cgw_region_def]
QED

(* At every winning resident state the returned choice is exactly the
   local ordinal in the lift of its orbit representative's selected move. *)
Theorem cgw_choose_fiber:
  cg_wellformed states charts /\ MEM s (cgw_region states charts) /\
  r = cg_root states charts s /\
  cs_pick (cg_reduce states charts) (cgw_region states charts) r = SOME (b,ys) ==>
  (cg_choose states charts (cgw_region states charts) s = SOME a <=>
     a < LENGTH (cg_moves (EL s states)) /\
     RTC (cso_step (cg_edges states charts))
         (r * cg_width states + b) (s * cg_width states + a))
Proof
  strip_tac >>
  `s < LENGTH states` by metis_tac[cgw_member] >>
  `RTC (cso_step (cg_states charts)) r s` by metis_tac[cgc_root_path] >>
  drule cgm_pick_slot >> strip_tac >>
  `cg_choose states charts (cgw_region states charts) s = cg_lift states charts r b s` by
    (qpat_x_assum `r = _` SUBST_ALL_TAC >> simp[cg_choose_def,cg_choose_in_def]) >>
  asm_rewrite_tac[] >>
  irule cgc_lift_exact >> asm_rewrite_tac[] >>
  irule csc_slot_unique >> metis_tac[cg_stable_def]
QED

Theorem cgw_choose_good:
  cg_wellformed states charts /\ MEM s (cgw_region states charts) /\
  cg_kind (EL s states) = 3 ==>
    ?a. cg_choose states charts (cgw_region states charts) s = SOME a /\
        csi_good states (cgw_region states charts) s a
Proof
  strip_tac >>
  qabbrev_tac `r = cg_root states charts s` >>
  `?b ys. cs_pick (cg_reduce states charts) (cgw_region states charts) r = SOME (b,ys)`
      by metis_tac[cgw_seed] >>
  drule cgm_pick_slot >> strip_tac >>
  `csi_good states (cgw_region states charts) r b` by simp[csi_good_def] >>
  `s < LENGTH states` by metis_tac[cgw_member] >>
  `RTC (cso_step (cg_states charts)) r s` by metis_tac[cgc_root_path] >>
  `?!a. a < LENGTH (cg_moves (EL s states)) /\ RTC (cso_step (cg_edges states charts))
       (r * cg_width states + b) (s * cg_width states + a)` by
    (irule csc_slot_unique >> metis_tac[cg_stable_def]) >>
  fs[EXISTS_UNIQUE_THM] >>
  `RTC (cso_step (cg_edges states charts)) (r*cg_width states+b) (s*cg_width states+a)`
     by simp[] >>
  qexists_tac `a` >> conj_tac >- metis_tac[cgw_choose_fiber] >>
  metis_tac[csi_good_path,cgw_region_def]
QED

Theorem cgw_choose_parallel:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\ a < LENGTH p ==>
   (cgb_selected states (cgw_region states charts)
         (cg_choose states charts (cgw_region states charts)) s a <=>
    cgb_selected states (cgw_region states charts)
         (cg_choose states charts (cgw_region states charts)) t (EL a p))
Proof
  strip_tac >>
  `MEM (s,t) (cg_states charts)` by metis_tac[cg_states_exact] >>
  `RTC (cso_step (cg_states charts)) s t` by metis_tac[cso_step_def,RTC_SINGLE] >>
  `(MEM s (cgw_region states charts) <=> MEM t (cgw_region states charts)) /\
       cg_kind (EL s states) = cg_kind (EL t states)` by metis_tac[csi_state_path,cgw_region_def] >>
  Cases_on `MEM s (cgw_region states charts)` >> simp[cgb_selected_def] >>
  Cases_on `cg_kind (EL s states) = 3` >> gvs[] >>
  drule_all cg_row_bounds >> strip_tac >>
  `cg_root states charts s = cg_root states charts t` by metis_tac[cgc_root_same] >>
  `?b ys. cs_pick (cg_reduce states charts) (cgw_region states charts) (cg_root states charts s)
             = SOME (b,ys)` by metis_tac[cgw_seed] >>
  `MEM (s * cg_width states + a,t * cg_width states + EL a p) (cg_edges states charts)`
    by metis_tac[cg_slot_edge] >>
  drule_all cg_row_permutation >> strip_tac >>
  metis_tac[cgw_choose_fiber,cgc_walk_edge]
QED

Theorem cgw_closed:
  cg_wellformed states charts ==>
    cgb_closed states charts (cgw_region states charts)
      (cg_choose states charts (cgw_region states charts))
Proof
  strip_tac >> simp[cgb_closed_def,cgb_parallel_def] >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac[csi_state_path,cgw_region_def,cso_step_def,RTC_SINGLE])
  >- metis_tac[cgw_choose_parallel] >>
  gen_tac >> strip_tac >>
  irule cgm_winning_local >> simp[cgw_region_def] >>
  metis_tac[cgw_choose_good,csi_good_def,cgw_region_def]
QED

Theorem cgw_winning_exact:
  cg_wellformed states charts ==>
  (MEM s (cgw_region states charts) <=>
   ?winning policy. MEM s winning /\ cgb_closed states charts winning policy)
Proof metis_tac[cgw_closed,cgb_closed_bound,cgw_region_def]
QED

Theorem cgw_checked_policy:
  cg_solution states charts = SOME (winning,rows,ranks) ==>
    cgb_closed states charts winning (ALOOKUP rows) /\
    (!s a. MEM (s,a) rows <=> s < LENGTH states /\ cg_choose states charts winning s = SOME a) /\
    (!s. MEM s winning <=> ?region policy. MEM s region /\ cgb_closed states charts region policy)
Proof
  strip_tac >> drule cgl_checked_lookup >> strip_tac >>
  drule (iffLR cg_solution_exact) >> strip_tac >>
  gvs[GSYM cgw_region_def] >>
  simp[cgw_closed,cg_policy_def,cg_assign_mem,MEM_COUNT_LIST,cgw_winning_exact]
QED
