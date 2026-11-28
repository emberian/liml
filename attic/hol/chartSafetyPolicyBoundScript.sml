Theory chartSafetyPolicyBound
Ancestors
  chartSafetyGame chartSafetyArena chartSafetyFixpoint chartSafetyOrbit
  list rich_list arithmetic pair relation pred_set option

(* A policy is only consulted on live resident states. Its values elsewhere
   are immaterial, including arbitrary entries in a total ambient table. *)
Definition cgb_selected_def:
  cgb_selected states region pol s a <=>
    MEM s region /\ cg_kind (EL s states) = 3 /\ pol s = SOME a
End

Definition cgb_parallel_def:
  cgb_parallel states charts region pol <=>
    (!s t. MEM (s,t) (cg_states charts) ==> (MEM s region <=> MEM t region)) /\
    (!g s t p a. MEM g charts /\ MEM (CGEdge s t p) g /\ a < LENGTH p ==>
       (cgb_selected states region pol s a <=>
        cgb_selected states region pol t (EL a p)))
End

Definition cgb_enabled_def:
  cgb_enabled m <=> cg_consent m /\ cg_targets m <> []
End

Definition cgb_local_def:
  cgb_local region pol s q <=>
    cg_safe q /\
    (cg_kind q = 1 \/
     cg_kind q = 2 /\
       (?m. MEM m (cg_moves q) /\ cgb_enabled m) /\
       (!m t. MEM m (cg_moves q) /\ cgb_enabled m /\ MEM t (cg_targets m) ==> MEM t region) \/
     cg_kind q = 3 /\
       ?a. pol s = SOME a /\ a < LENGTH (cg_moves q) /\
           cg_consent (EL a (cg_moves q)) /\ cs_guard region (cg_targets (EL a (cg_moves q))))
End

Definition cgb_closed_def:
  cgb_closed states charts region pol <=>
    cgb_parallel states charts region pol /\
    !s. MEM s region ==> s < LENGTH states /\ cgb_local region pol s (EL s states)
End

Triviality cgb_graph_constancy:
  (!v u. MEM (v,u) edges ==> (P v <=> P u)) ==>
    !v u. RTC (cso_step edges) v u ==> (P v <=> P u)
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[cso_step_def] >> metis_tac[]
QED

(* A selected section is the graph of a single-valued function. Two
   selected flat vertices above the same state have equal local ordinals. *)
Triviality cgb_digits:
  0 < w /\ v DIV w = u DIV w /\ v MOD w = u MOD w ==> v = u
Proof metis_tac[DIVISION]
QED

Triviality cgb_width_bound:
  s < LENGTH states /\ a < LENGTH (cg_moves (EL s states)) ==> a < cg_width states
Proof metis_tac[cg_width_bound,LESS_TRANS]
QED

Definition cgb_flat_def:
  cgb_flat states region pol v <=>
    cgb_selected states region pol (v DIV cg_width states) (v MOD cg_width states)
End

Triviality cgb_flat_slot:
  a < cg_width states ==>
    (cgb_flat states region pol (s * cg_width states + a) <=> cgb_selected states region pol s a)
Proof simp[cgb_flat_def,DIV_MULT,MOD_TIMES]
QED

Triviality cgb_edges_parallel:
  cg_wellformed states charts /\ cgb_parallel states charts region pol ==>
    !u v. MEM (u,v) (cg_edges states charts) ==>
           (cgb_flat states region pol u <=> cgb_flat states region pol v)
Proof
  simp[cg_edges_exact,cgb_parallel_def] >> rpt strip_tac >> gvs[] >>
  `s < LENGTH states /\ t < LENGTH states` by metis_tac[cg_row_bounds] >>
  `a < LENGTH (cg_moves (EL s states)) /\ EL a p < LENGTH (cg_moves (EL t states))`
     by metis_tac[cg_row_permutation] >>
  metis_tac[cgb_flat_slot,cgb_width_bound,ADD_COMM]
QED

Theorem cgb_selected_stable:
  cg_wellformed states charts /\ cgb_parallel states charts region pol /\
  s < LENGTH states /\ a < LENGTH (cg_moves (EL s states)) /\
  cgb_selected states region pol s a ==> cg_stable states charts s a
Proof
  strip_tac >>
  `!u v. RTC (cso_step (cg_edges states charts)) u v ==>
          (cgb_flat states region pol u <=> cgb_flat states region pol v)` by
      (match_mp_tac (Q.INST [`P` |-> `cgb_flat states region pol`] cgb_graph_constancy) >>
       metis_tac[cgb_edges_parallel]) >>
  `cgb_flat states region pol (s * cg_width states + a)` by
      metis_tac[cgb_flat_slot,cgb_width_bound] >>
  rewrite_tac[cg_stable_def,cso_coherent_exact] >> BETA_TAC >>
  map_every qx_gen_tac [`u`,`v`] >> strip_tac >>
  `cgb_flat states region pol u /\ cgb_flat states region pol v` by metis_tac[] >>
  fs[cgb_flat_def,cgb_selected_def] >>
  irule cgb_digits >> qexists_tac `cg_width states` >>
  reverse conj_tac >- metis_tac[optionTheory.SOME_11] >>
  simp[cg_width_def]
QED

Triviality cgb_env_target:
  MEM t (FLAT (MAP SND (cg_available moves))) <=>
    ?m. MEM m moves /\ cgb_enabled m /\ MEM t (cg_targets m)
Proof
  simp[MEM_FLAT,MEM_MAP,EXISTS_PROD,cg_available_mem,PULL_EXISTS,cgb_enabled_def] >>
  eq_tac >> rw[]
  >- (qexists_tac `EL p_1 moves` >> simp[] >> metis_tac[MEM_EL])
  >> fs[MEM_EL] >> metis_tac[]
QED

Triviality cgb_inhabited:
  xs <> [] <=> ?x. MEM x xs
Proof Cases_on `xs` >> simp[] >> metis_tac[]
QED

Triviality cgb_env_nonempty:
  FLAT (MAP SND (cg_available moves)) <> [] <=>
     ?m. MEM m moves /\ cgb_enabled m
Proof
  once_rewrite_tac[cgb_inhabited] >> simp[cgb_env_target] >>
  metis_tac[cgb_enabled_def,cgb_inhabited]
QED

Theorem cgb_env_exact:
  cs_guard region (FLAT (MAP SND (cg_available moves))) <=>
    (?m. MEM m moves /\ cgb_enabled m) /\
    (!m t. MEM m moves /\ cgb_enabled m /\ MEM t (cg_targets m) ==> MEM t region)
Proof
  simp[cs_guard_def,cgb_env_nonempty,EVERY_MEM,cgb_env_target] >> metis_tac[]
QED

Theorem cgb_local_accept:
  cg_wellformed states charts /\ cgb_parallel states charts region pol /\
  MEM s region /\ s < LENGTH states /\ cgb_local region pol s (EL s states) ==>
    cs_accept region (EL s (cg_reduce states charts))
Proof
  strip_tac >> simp[cg_reduce_el,cg_reduce_at_def,oEL_THM] >>
  Cases_on `EL s states` >> gvs[cgb_local_def,cg_safe_def,cg_kind_def,cg_moves_def] >>
  simp[cs_accept_def,cgb_env_exact] >>
  simp[EXISTS_MEM,EXISTS_PROD,MEM_FILTER,cg_available_mem] >>
  metis_tac[cgb_selected_stable,cgb_selected_def,cg_kind_def,cg_moves_def,cs_guard_def]
QED

Theorem cgb_closed_bound:
  cg_wellformed states charts /\ cgb_closed states charts region pol /\ MEM s region ==>
    MEM s (cs_solve (cg_reduce states charts))
Proof
  rw[cgb_closed_def,cs_closed_exact] >> qexists_tac `region` >>
  simp[] >> metis_tac[cgb_local_accept]
QED

Theorem cgb_checked_exclusion:
  cg_check states charts win policy ranks /\ ~MEM s win ==>
  !region pol. cgb_closed states charts region pol ==> ~MEM s region
Proof
  simp[cg_check_def,cg_solution_exact] >> metis_tac[cgb_closed_bound]
QED
