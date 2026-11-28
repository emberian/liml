Theory chartSafetyMenu
Ancestors chartSafetyGame chartSafetyPolicyBound chartSafetyArena
  chartSafetyFixpoint arithmetic list rich_list pair option

(* A selected representative names a physical menu occurrence. Its consent
   and all of its successors therefore come directly from the input arena. *)
Theorem cgm_pick_slot:
  cs_pick (cg_reduce states charts) region r = SOME (b,ys) ==>
    r < LENGTH states /\ b < LENGTH (cg_moves (EL r states)) /\
    cg_stable states charts r b /\ cg_consent (EL b (cg_moves (EL r states))) /\
    cs_guard region (cg_targets (EL b (cg_moves (EL r states))))
Proof
  strip_tac >> drule cs_pick_safe >> simp[] >> strip_tac >>
  Cases_on `EL r states` >> gvs[cg_moves_def] >>
  mp_tac (Q.INST [`s` |-> `r`] cg_reduce_el) >> simp[cg_reduce_at_def,oEL_THM] >>
  BasicProvers.every_case_tac >> rw[] >> gvs[MEM_FILTER,cg_available_mem]
QED

Theorem cgm_seed_exists:
  MEM r (cs_solve (cg_reduce states charts)) /\ cg_kind (EL r states) = 3 ==>
    ?b ys. cs_pick (cg_reduce states charts) (cs_solve (cg_reduce states charts)) r = SOME (b,ys)
Proof
  strip_tac >> drule (iffLR cs_solve_member) >> simp[] >> strip_tac >>
  Cases_on `EL r states` >> gvs[cg_kind_def] >>
  mp_tac (Q.INST [`s` |-> `r`] cg_reduce_el) >> simp[cg_reduce_at_def,oEL_THM] >>
  BasicProvers.every_case_tac >> rw[] >> gvs[cs_accept_def] >>
  mp_tac (Q.INST [`arena` |-> `cg_reduce states charts`,`i` |-> `r`,
     `region` |-> `cs_solve (cg_reduce states charts)`,
     `entries` |-> `FILTER (λ(a,ys). cg_stable states charts r a) (cg_available l)`]
     cs_pick_winning) >> simp[cs_accept_def,EXISTS_PROD] >> metis_tac[]
QED

(* The environment may choose every enabled successor. The resident uses
   the action transported from its representative. Both obligations refer
   to the original arena and the same winning region. *)
Theorem cgm_winning_local:
  cg_wellformed states charts /\ region = cs_solve (cg_reduce states charts) /\
  MEM s region /\
  (cg_kind (EL s states) = 3 ==>
     ?a. pol s = SOME a /\ a < LENGTH (cg_moves (EL s states)) /\
         cg_consent (EL a (cg_moves (EL s states))) /\
         cs_guard region (cg_targets (EL a (cg_moves (EL s states))))) ==>
    s < LENGTH states /\ cgb_local region pol s (EL s states)
Proof
  strip_tac >>
  `s < LENGTH states /\ cs_accept region (EL s (cg_reduce states charts))`
     by metis_tac[cs_solve_member,cg_reduce_length] >>
  `cg_kind (EL s states) < 4` by
    (fs[cg_wellformed_def,EVERY_MEM] >>
     metis_tac[cg_node_ok_def,MEM_EL]) >>
  Cases_on `EL s states` >> gvs[cgb_local_def,cg_kind_def,cg_safe_def,cg_moves_def] >>
  mp_tac cg_reduce_el >> simp[cg_reduce_at_def,oEL_THM] >>
  BasicProvers.every_case_tac >> rw[] >> gvs[cs_accept_def,cgb_env_exact] >> metis_tac[]
QED
