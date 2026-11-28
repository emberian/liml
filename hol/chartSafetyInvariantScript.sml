Theory chartSafetyInvariant
Ancestors chartSafetyGame chartSafetyArena chartSafetyOrbit chartSafetyFixpoint relation list rich_list arithmetic pair

(* A chart can permute or repeat successors. Safety only depends on
   coverage in each direction, including whether a move has any outcome. *)
Definition csi_cover_def:
  csi_cover related xs ys <=>
    (!x. MEM x xs ==> ?y. MEM y ys /\ related x y) /\
    (!y. MEM y ys ==> ?x. MEM x xs /\ related x y)
End

Definition csi_respects_def:
  csi_respects related region <=> !s t. related s t ==> (MEM s region <=> MEM t region)
End

Triviality csi_nonempty:
  xs <> [] <=> ?x. MEM x xs
Proof Cases_on `xs` >> simp[] >> metis_tac[]
QED

Theorem csi_guard_transfer:
  csi_cover related xs ys /\ csi_respects related region ==>
  (cs_guard region xs <=> cs_guard region ys)
Proof
  simp[csi_cover_def,csi_respects_def,cs_guard_def,EVERY_MEM,csi_nonempty] >> metis_tac[]
QED

(* Check the unrolling once for any invariant frontier. This then applies
   to every removal round, not only to the final region. *)
Theorem csi_round_transfer:
  (!s t. related s t ==> (s < LENGTH arena <=> t < LENGTH arena)) /\
  (!region s t. csi_respects related region /\ related s t /\ s < LENGTH arena ==>
       (cs_accept region (EL s arena) <=> cs_accept region (EL t arena))) ==>
  !n. csi_respects related (cs_round arena n)
Proof
  strip_tac >> Induct >> simp[cs_round_def,csi_respects_def,cs_step_member,MEM_COUNT_LIST] >>
  metis_tac[]
QED

Theorem csi_env_cover:
  csi_cover (λl r. csi_cover rel (SND l) (SND r)) left right ==>
  csi_cover rel (FLAT (MAP SND left)) (FLAT (MAP SND right))
Proof
  simp[csi_cover_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem csi_controller_transfer:
  csi_respects rel region /\
  csi_cover (λl r. csi_cover rel (SND l) (SND r)) left right ==>
  (cs_accept region (CSAct left) <=> cs_accept region (CSAct right))
Proof
  simp[cs_accept_def,EXISTS_MEM,Once csi_cover_def] >> metis_tac[csi_guard_transfer]
QED

Definition csi_link_def:
  csi_link charts i j <=> MEM (i,j) (cg_states charts)
End

Triviality csi_move_row:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\ a < LENGTH p ==>
    let left = EL a (cg_moves (EL s states));
        right = EL (EL a p) (cg_moves (EL t states))
    in cg_consent left = cg_consent right /\
       csi_cover (csi_link charts) (cg_targets left) (cg_targets right)
Proof
  simp[LET_THM,csi_cover_def,csi_link_def,cg_states_exact] >>
  metis_tac[cg_row_transfer,cg_transfer_exact]
QED

Triviality csi_cover_nonempty:
  csi_cover rel xs ys ==> (xs <> [] <=> ys <> [])
Proof pure_rewrite_tac[csi_cover_def,csi_nonempty] >> metis_tac[]
QED

Theorem csi_filtered_menus:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\
  (!a. a < LENGTH p ==> (keep a <=> keep' (EL a p))) ==>
  csi_cover (λl r. csi_cover (csi_link charts) (SND l) (SND r))
    (FILTER (λ(a,ys). keep a) (cg_available (cg_moves (EL s states))))
    (FILTER (λ(b,ys). keep' b) (cg_available (cg_moves (EL t states))))
Proof
  strip_tac >> drule_all cg_row_permutation >> strip_tac >>
  once_rewrite_tac[csi_cover_def] >>
  simp[FORALL_PROD,EXISTS_PROD,MEM_FILTER,cg_available_mem] >>
  conj_tac >> rpt strip_tac >> gvs[]
  >- (rename1 `cg_consent (EL i (cg_moves (EL s states)))` >> qexists_tac `EL i p` >>
      `i < LENGTH p` by simp[] >>
      drule_all (Q.INST [`a` |-> `i`] csi_move_row) >> simp[LET_THM] >>
      metis_tac[csi_cover_nonempty]) >>
  rename1 `cg_consent (EL j (cg_moves (EL t states)))` >>
  `?i. i < LENGTH p /\ EL i p = j` by metis_tac[] >>
  qexists_tac `i` >>
  drule_all (Q.INST [`a` |-> `i`] csi_move_row) >> simp[LET_THM] >>
  metis_tac[csi_cover_nonempty]
QED

Triviality csi_path_reverse:
  !u v. RTC (cso_step edges) u v ==> RTC (cso_step edges) v u
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  metis_tac[RTC_RULES_RIGHT1,cso_step_def]
QED

Theorem csi_stable_path:
  RTC (cso_step (cg_edges states charts))
      (s * cg_width states + a) (t * cg_width states + b) ==>
  (cg_stable states charts s a <=> cg_stable states charts t b)
Proof
  simp[cg_stable_def,cso_coherent_exact] >> metis_tac[RTC_TRANS,csi_path_reverse]
QED

Triviality csi_stable_row:
  MEM g charts /\ MEM (CGEdge s t p) g /\ a < LENGTH p ==>
  (cg_stable states charts s a <=> cg_stable states charts t (EL a p))
Proof
  strip_tac >> irule csi_stable_path >> irule RTC_SUBSET >>
  simp[cso_step_def,cg_edges_exact] >> metis_tac[]
QED

Triviality csi_reduced_node:
  s < LENGTH states ==>
    EL s (cg_reduce states charts) =
      let q = EL s states;
          ms = cg_available (cg_moves q)
      in if ~cg_safe q \/ cg_kind q = 0 then CSLoss
         else if cg_kind q = 1 then CSGoal
         else if cg_kind q = 2 then CSEnv (FLAT (MAP SND ms))
         else CSAct (FILTER (λ(a,ys). cg_stable states charts s a) ms)
Proof
  strip_tac >> Cases_on `EL s states` >>
  simp[cg_reduce_el,cg_reduce_at_def,oEL_THM,cg_safe_def,cg_kind_def,cg_moves_def]
QED

Triviality csi_keep_all:
  FILTER (λ(a,ys). T) xs = xs
Proof simp[FILTER_EQ_ID,EVERY_MEM,FORALL_PROD]
QED

Triviality csi_accept_row:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\
  csi_respects (csi_link charts) region ==>
  (cs_accept region (EL s (cg_reduce states charts)) <=>
   cs_accept region (EL t (cg_reduce states charts)))
Proof
  strip_tac >>
  drule_all cg_row_bounds >> strip_tac >> drule_all cg_row_labels >> strip_tac >>
  drule_all (Q.INST [`keep` |-> `λ(a:num). T`, `keep'` |-> `λ(a:num). T`] csi_filtered_menus |> SIMP_RULE (srw_ss()) [csi_keep_all]) >>
  strip_tac >>
  `!a. a < LENGTH p ==> (cg_stable states charts s a <=> cg_stable states charts t (EL a p))`
    by metis_tac[csi_stable_row] >>
  drule_all (Q.INST [`keep` |-> `cg_stable states charts s`,
                     `keep'` |-> `cg_stable states charts t`] csi_filtered_menus) >>
  strip_tac >> simp[csi_reduced_node] >> rw[] >>
  TRY (irule csi_controller_transfer >> qexists_tac `csi_link charts` >> simp[] >> NO_TAC) >>
  simp[cs_accept_def] >> irule csi_guard_transfer >>
  qexists_tac `csi_link charts` >> simp[] >> irule csi_env_cover >> simp[]
QED

Theorem csi_round:
  cg_wellformed states charts ==>
  !n. csi_respects (csi_link charts) (cs_round (cg_reduce states charts) n)
Proof
  strip_tac >> irule csi_round_transfer >> simp[csi_link_def,cg_states_exact] >>
  metis_tac[cg_row_bounds,csi_accept_row,csi_link_def]
QED

Theorem csi_solved:
  cg_wellformed states charts ==>
  csi_respects (csi_link charts) (cs_solve (cg_reduce states charts))
Proof simp[cs_solve_def,csi_round]
QED

Triviality csi_walk_cong:
  (!u v. MEM (u,v) edges ==> f u = f v) ==>
  !s t. RTC (cso_step edges) s t ==> f s = f t
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[cso_step_def] >> metis_tac[]
QED

Theorem csi_state_path:
  cg_wellformed states charts /\ RTC (cso_step (cg_states charts)) s t ==>
  (MEM s (cs_solve (cg_reduce states charts)) <=> MEM t (cs_solve (cg_reduce states charts))) /\
  cg_kind (EL s states) = cg_kind (EL t states) /\
  cg_safe (EL s states) = cg_safe (EL t states) /\ (s < LENGTH states <=> t < LENGTH states)
Proof
  strip_tac >>
  qabbrev_tac `f = λu. (MEM u (cs_solve (cg_reduce states charts)), cg_kind (EL u states),
                         cg_safe (EL u states), u < LENGTH states)` >>
  `!u v. MEM (u,v) (cg_states charts) ==> f u = f v`
    by (rpt gen_tac >> simp[Abbr `f`,cg_states_exact] >>
        metis_tac[csi_solved,csi_respects_def,csi_link_def,cg_states_exact,cg_row_labels,cg_row_bounds]) >>
  drule csi_walk_cong >> disch_then (qspecl_then [`s`,`t`] mp_tac) >>
  simp[Abbr `f`]
QED

Definition csi_good_def:
  csi_good states region s a <=>
    a < LENGTH (cg_moves (EL s states)) /\
    cg_consent (EL a (cg_moves (EL s states))) /\
    cs_guard region (cg_targets (EL a (cg_moves (EL s states))))
End

Triviality csi_good_row:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\
  csi_respects (csi_link charts) region /\ a < LENGTH p ==>
  (csi_good states region s a <=> csi_good states region t (EL a p))
Proof
  strip_tac >> drule_all cg_row_permutation >> strip_tac >>
  drule_all csi_move_row >> simp[LET_THM] >> strip_tac >>
  drule_all csi_guard_transfer >> simp[csi_good_def] >> metis_tac[]
QED

Triviality csi_decode:
  a < w ==> (s*w+a) DIV w = s /\ (s*w+a) MOD w = a
Proof metis_tac[DIV_MULT,MOD_MULT,ADD_COMM,MULT_COMM]
QED

Triviality csi_decode_comm:
  a < w ==> (a+s*w) DIV w = s /\ (a+s*w) MOD w = a
Proof metis_tac[csi_decode,ADD_COMM]
QED

Triviality csi_decode_row:
  cg_wellformed states charts /\ MEM g charts /\ MEM (CGEdge s t p) g /\ a < LENGTH p ==>
    a < cg_width states /\ EL a p < cg_width states
Proof metis_tac[cg_row_permutation,cg_width_bound,cg_row_bounds,LESS_TRANS]
QED

Triviality csi_flat_good:
  cg_wellformed states charts /\ csi_respects (csi_link charts) region /\
  MEM (u,v) (cg_edges states charts) ==>
  (csi_good states region (u DIV cg_width states) (u MOD cg_width states) <=>
   csi_good states region (v DIV cg_width states) (v MOD cg_width states))
Proof
  rw[cg_edges_exact] >> drule_all csi_decode_row >> strip_tac >>
  simp[csi_decode,csi_decode_comm] >> drule_all csi_good_row >> simp[]
QED

Theorem csi_good_path:
  cg_wellformed states charts /\ s < LENGTH states /\ t < LENGTH states /\
  a < LENGTH (cg_moves (EL s states)) /\ b < LENGTH (cg_moves (EL t states)) /\
  RTC (cso_step (cg_edges states charts)) (s*cg_width states+a) (t*cg_width states+b) ==>
  (csi_good states (cs_solve (cg_reduce states charts)) s a <=>
   csi_good states (cs_solve (cg_reduce states charts)) t b)
Proof
  strip_tac >> qabbrev_tac `w = cg_width states` >>
  qabbrev_tac `region = cs_solve (cg_reduce states charts)` >>
  `a < w /\ b < w` by (simp[Abbr `w`] >> metis_tac[cg_width_bound,LESS_TRANS]) >>
  `csi_respects (csi_link charts) region` by simp[Abbr `region`,csi_solved] >>
  qabbrev_tac `f = λu. csi_good states region (u DIV w) (u MOD w)` >>
  `!u v. MEM (u,v) (cg_edges states charts) ==> f u = f v`
    by (simp[Abbr `f`,Abbr `w`] >> metis_tac[csi_flat_good]) >>
  drule csi_walk_cong >>
  disch_then (qspecl_then [`s*w+a`,`t*w+b`] mp_tac) >>
  simp[Abbr `f`,csi_decode,csi_decode_comm]
QED
