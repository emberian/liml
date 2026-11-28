Theory chartSafetyChartStabilizer
Ancestors chartSafetyStabilizer chartSafetyArena chartSafetyOrbit relation arithmetic list pair option pred_set

(* The label p identifies the row's full permutation; several chart
   generators can supply the same row without affecting reachability. *)
Definition cgs_named_def:
  cgs_named charts p s t <=> ?gen. MEM gen charts /\ MEM (CGEdge s t p) gen
End
Definition cgs_fiber_def:
  cgs_fiber states s a <=> s < LENGTH states /\ a < LENGTH (cg_moves (EL s states))
End
Definition cgs_carry_def:
  cgs_carry p (s:num) (t:num) a = EL a p
End
Definition cgs_encode_def:
  cgs_encode states (s,a) = s*cg_width states + a
End
Definition cgs_decode_def:
  cgs_decode states v = (v DIV (cg_width states),v MOD (cg_width states))
End

Triviality cgs_fiber_in[simp]:
  a IN cgs_fiber states s <=> cgs_fiber states s a
Proof simp[IN_DEF]
QED

Theorem cgs_encode_valid:
  s < LENGTH states /\ a < LENGTH (cg_moves (EL s states)) ==>
  cgs_decode states (s*cg_width states+a) = (s,a)
Proof
  strip_tac >> `a < cg_width states` by metis_tac[cg_width_bound,LESS_TRANS] >>
  simp[cgs_decode_def,DIV_MULT,MOD_MULT]
QED

Theorem cgs_decode_total:
  cgs_encode states (cgs_decode states v) = v
Proof
  `0 < cg_width states` by simp[cg_width_def] >>
  pure_rewrite_tac[cgs_decode_def,cgs_encode_def] >> metis_tac[DIVISION]
QED

Theorem cgs_chart:
  cg_wellformed states charts ==>
  css_chart (cgs_named charts) (cgs_fiber states) cgs_carry
Proof
  simp[css_chart_def,cgs_named_def] >> rpt strip_tac >>
  drule_all cg_row_permutation >> drule_all cg_row_bounds >>
  simp[BIJ_DEF,INJ_DEF,SURJ_DEF,IN_DEF,cgs_fiber_def,cgs_carry_def] >> metis_tac[]
QED

Theorem cgs_state_walk:
  css_walk (css_base (cgs_named charts)) s t <=> RTC (cso_step (cg_states charts)) s t
Proof
  `(λu v. css_base (cgs_named charts) u v \/ css_base (cgs_named charts) v u) =
      cso_step (cg_states charts)`
    by (simp[FUN_EQ_THM,css_base_def,cgs_named_def,cso_step_def,cg_states_exact] >> metis_tac[]) >>
  simp[css_walk_def]
QED

Triviality cgs_action_image:
  cg_wellformed states charts ==>
  !u v. css_edge (cgs_named charts) (cgs_fiber states) cgs_carry u v ==>
    MEM (cgs_encode states u,cgs_encode states v) (cg_edges states charts)
Proof
  strip_tac >> simp[FORALL_PROD] >> rpt gen_tac >>
  simp[css_edge_def,cgs_fiber_def,cgs_named_def,cgs_carry_def] >> strip_tac >>
  gvs[cgs_encode_def,cg_edges_exact] >>
  qexistsl_tac [`gen`,`p_1`,`p_1'`,`k`,`p_2`] >> simp[] >>
  metis_tac[cg_row_permutation]
QED

Triviality cgs_row_coordinates:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen /\ a < LENGTH p ==>
  cgs_decode states (s*cg_width states+a) = (s,a) /\
  cgs_decode states (t*cg_width states+EL a p) = (t,EL a p) /\
  cgs_fiber states s a /\ cgs_fiber states t (EL a p)
Proof
  strip_tac >>
  drule_all cg_row_bounds >> strip_tac >> drule_all cg_row_permutation >> strip_tac >>
  `a < LENGTH (cg_moves (EL s states)) /\ EL a p < LENGTH (cg_moves (EL t states))`
      by metis_tac[] >>
  pure_rewrite_tac [cgs_fiber_def] >> metis_tac[cgs_encode_valid]
QED

Triviality cgs_action_preimage:
  cg_wellformed states charts ==>
  !u v. MEM (u,v) (cg_edges states charts) ==>
    css_edge (cgs_named charts) (cgs_fiber states) cgs_carry (cgs_decode states u) (cgs_decode states v)
Proof
  simp[cg_edges_exact] >> rpt strip_tac >> gvs[] >>
  drule_all cgs_row_coordinates >> simp[css_edge_def,cgs_carry_def,cgs_named_def] >> metis_tac[]
QED

Theorem cgs_raw_edge_projects:
  cg_wellformed states charts /\ MEM (u,v) (cg_edges states charts) ==>
    MEM (u DIV cg_width states,v DIV cg_width states) (cg_states charts)
Proof
  simp[cg_edges_exact] >> rpt strip_tac >> gvs[] >>
  drule_all cgs_row_coordinates >> simp[cgs_decode_def,cg_states_exact] >> metis_tac[]
QED

Triviality cgs_word_walk:
  css_walk (λu v. MEM (u,v) edges) i j <=> RTC (cso_step edges) i j
Proof
  `(λu v. MEM (u,v) edges \/ MEM (v,u) edges) = cso_step edges` by
    simp[FUN_EQ_THM,cso_step_def] >>
  pure_rewrite_tac[css_walk_def] >> BETA_TAC >> asm_rewrite_tac[]
QED

Theorem cgs_walk_forward:
  cg_wellformed states charts ==>
  !s a t b. css_component (cgs_named charts) (cgs_fiber states) cgs_carry s a t b ==>
    RTC (cso_step (cg_edges states charts)) (cgs_encode states (s,a)) (cgs_encode states (t,b))
Proof
  strip_tac >>
  qspecl_then [`css_edge (cgs_named charts) (cgs_fiber states) cgs_carry`,
               `λu v. MEM (u,v) (cg_edges states charts)`, `cgs_encode states`] mp_tac
    (Q.GENL [`edge`,`B`,`f`] css_map) >>
  simp[cgs_action_image,cgs_word_walk] >> simp[FORALL_PROD,css_component_def]
QED

Theorem cgs_walk_backward:
  cg_wellformed states charts ==>
  !u v. RTC (cso_step (cg_edges states charts)) u v ==>
    css_walk (css_edge (cgs_named charts) (cgs_fiber states) cgs_carry)
      (cgs_decode states u) (cgs_decode states v)
Proof
  strip_tac >>
  qspecl_then [`λu v. MEM (u,v) (cg_edges states charts)`,
               `css_edge (cgs_named charts) (cgs_fiber states) cgs_carry`,
               `cgs_decode states`] mp_tac (Q.GENL [`edge`,`B`,`f`] css_map) >>
  simp[cgs_action_preimage,cgs_word_walk]
QED

Theorem cgs_reachable_slot:
  cg_wellformed states charts /\ cgs_fiber states s a /\ cgs_fiber states t b ==>
  (css_component (cgs_named charts) (cgs_fiber states) cgs_carry s a t b <=>
   RTC (cso_step (cg_edges states charts)) (s*cg_width states+a) (t*cg_width states+b))
Proof
  strip_tac >>
  `cgs_decode states (s*cg_width states+a) = (s,a) /\
   cgs_decode states (t*cg_width states+b) = (t,b)` by metis_tac[cgs_fiber_def,cgs_encode_valid] >>
  eq_tac >> strip_tac
  >- (drule_all cgs_walk_forward >> pure_rewrite_tac[cgs_encode_def] >> simp[]) >>
  drule_all cgs_walk_backward >> asm_rewrite_tac[css_component_def]
QED

Theorem cgs_fixed:
  cg_wellformed states charts /\ cgs_fiber states s a ==>
  (css_fixed (cgs_named charts) (cgs_fiber states) cgs_carry s a <=>
   cso_fixed (λv. v DIV cg_width states) (cg_edges states charts) (s*cg_width states+a))
Proof
  strip_tac >>
  `cgs_decode states (s*cg_width states+a) = (s,a)` by metis_tac[cgs_encode_valid,cgs_fiber_def] >>
  `(s*cg_width states+a) DIV cg_width states = s` by fs[cgs_decode_def] >>
  pure_rewrite_tac[css_fixed_def,cso_fixed_exact] >> BETA_TAC >> asm_rewrite_tac[] >> eq_tac >> rpt strip_tac
  >- (rename1 `RTC _ _ v` >>
      `css_component (cgs_named charts) (cgs_fiber states) cgs_carry s a s (v MOD cg_width states)`
        by metis_tac[cgs_walk_backward,cgs_decode_def,css_component_def] >>
      `v MOD cg_width states = a` by metis_tac[] >>
      qspecl_then [`states`,`v`] mp_tac (Q.GENL [`states`,`v`] cgs_decode_total) >>
      asm_rewrite_tac[cgs_decode_def,cgs_encode_def] >> metis_tac[]) >>
  rename1 `css_component _ _ _ s a s b` >>
  `cgs_fiber states s b` by metis_tac[css_component_typed,cgs_fiber_in] >>
  `RTC (cso_step (cg_edges states charts)) (s*cg_width states+a) (s*cg_width states+b)`
     by metis_tac[cgs_reachable_slot] >>
  `cgs_decode states (s*cg_width states+b) = (s,b)` by metis_tac[cgs_encode_valid,cgs_fiber_def] >>
  `(s*cg_width states+b) DIV cg_width states = s` by metis_tac[cgs_decode_def,PAIR_EQ] >>
  qpat_x_assum `!v. RTC _ _ v /\ _ ==> _` (qspec_then `s*cg_width states+b` mp_tac) >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem csc_fixed_slot_unique:
  cg_wellformed states charts /\ r < LENGTH states /\ b < LENGTH (cg_moves (EL r states)) /\
  cso_fixed (λv. v DIV cg_width states) (cg_edges states charts) (r*cg_width states+b) /\
  RTC (cso_step (cg_states charts)) r s ==>
  ?!a. a < LENGTH (cg_moves (EL s states)) /\
       RTC (cso_step (cg_edges states charts)) (r*cg_width states+b) (s*cg_width states+a)
Proof
  strip_tac >>
  `cgs_fiber states r b` by simp[cgs_fiber_def] >>
  `?!a. css_component (cgs_named charts) (cgs_fiber states) cgs_carry r b s a`
     by metis_tac[css_unique_fibers,cgs_chart,cgs_fixed,cgs_state_walk,cgs_fiber_in] >>
  qpat_x_assum `?!a. _` (strip_assume_tac o REWRITE_RULE[EXISTS_UNIQUE_THM]) >>
  pure_rewrite_tac[EXISTS_UNIQUE_THM] >>
  rename1 `css_component _ _ _ r b s witness` >>
  `cgs_fiber states s witness` by metis_tac[css_component_typed,cgs_fiber_in] >>
  `s < LENGTH states` by metis_tac[cgs_fiber_def] >>
  metis_tac[cgs_reachable_slot,cgs_fiber_def]
QED

Theorem csc_slot_unique:
  cg_wellformed states charts /\ r < LENGTH states /\ b < LENGTH (cg_moves (EL r states)) /\
  cso_coherent (λv. v DIV cg_width states) (cg_edges states charts) (r*cg_width states+b) /\
  RTC (cso_step (cg_states charts)) r s ==>
  ?!a. a < LENGTH (cg_moves (EL s states)) /\
       RTC (cso_step (cg_edges states charts)) (r*cg_width states+b) (s*cg_width states+a)
Proof
  strip_tac >> irule csc_fixed_slot_unique >> simp[] >>
  fs[cso_coherent_exact,cso_fixed_exact] >> metis_tac[RTC_REFL]
QED

Theorem cgs_parallel_section:
  cg_wellformed states charts /\ cgs_fiber states s a ==>
  (cso_fixed (λv. v DIV cg_width states) (cg_edges states charts) (s*cg_width states+a) <=>
   ?!sec. css_parallel (cgs_named charts) (cgs_fiber states) cgs_carry s sec /\ sec s = SOME a)
Proof metis_tac[cgs_fixed,cgs_chart,css_stabilizer_section,IN_DEF]
QED

(* Every reached flat vertex decodes to the point picked by the section.
   This lets the finite checker test the root fiber alone. *)
Theorem cgs_parallel_member:
  cg_wellformed states charts /\ cgs_fiber states s a /\
  css_parallel (cgs_named charts) (cgs_fiber states) cgs_carry s sec /\ sec s = SOME a /\
  RTC (cso_step (cg_edges states charts)) (s*cg_width states+a) v ==>
  sec (v DIV cg_width states) = SOME (v MOD cg_width states)
Proof
  strip_tac >>
  `cgs_decode states (s*cg_width states+a) = (s,a)` by metis_tac[cgs_encode_valid,cgs_fiber_def] >>
  drule_all cgs_walk_backward >> simp[cgs_decode_def,GSYM css_component_def] >>
  metis_tac[css_parallel_path]
QED

Theorem cgs_fixed_coherent:
  cg_wellformed states charts /\ cgs_fiber states s a ==>
  (cso_fixed (λv. v DIV cg_width states) (cg_edges states charts) (s*cg_width states+a) <=>
   cso_coherent (λv. v DIV cg_width states) (cg_edges states charts) (s*cg_width states+a))
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `?sec. css_parallel (cgs_named charts) (cgs_fiber states) cgs_carry s sec /\ sec s = SOME a`
        by metis_tac[cgs_parallel_section,EXISTS_UNIQUE_THM] >>
      pure_rewrite_tac[cso_coherent_exact] >> BETA_TAC >> rpt strip_tac >>
      `u MOD cg_width states = v MOD cg_width states` by metis_tac[cgs_parallel_member,SOME_11] >>
      `cgs_decode states u = cgs_decode states v` by simp[cgs_decode_def] >>
      metis_tac[cgs_decode_total]) >>
  simp[cso_coherent_exact,cso_fixed_exact] >> metis_tac[RTC_REFL]
QED
