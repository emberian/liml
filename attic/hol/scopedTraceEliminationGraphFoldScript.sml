Theory scopedTraceEliminationGraphFold
Ancestors scopedTraceEliminationGraph scopedTraceElimination list option pair
(* _original_leaf walks from the target towards the seed, carrying a suffix
   map to the final destination. stg_contract instead starts at the seed.
   Checked rows make the two orders agree even on the literal slot list. *)
Definition stg_original_def:
  stg_original (STGSeed c k) suffix = SOME suffix /\
  stg_original (STGVia b d m) suffix =
    OPTION_BIND (stg_compose m suffix) (stg_original b)
End

Triviality stg_original_via:
  stg_checked w b /\ stg_map (stg_row (stg_tip b)) (stg_row d) edge /\
  stg_map (stg_row d) dst suffix /\
  (!s. stg_map (stg_row (stg_tip b)) dst s ==>
    stg_original b s = OPTION_BIND (stg_contract b) (λa. stg_compose a s)) ==>
  stg_original (STGVia b d edge) suffix =
    OPTION_BIND (stg_contract (STGVia b d edge)) (λa. stg_compose a suffix)
Proof
  strip_tac >>
  `?a. stg_contract b = SOME a /\ stg_map (stg_row (stg_first b)) (stg_row (stg_tip b)) a`
    by metis_tac[stg_contract_exact] >>
  `?bc. stg_compose edge suffix = SOME bc /\ stg_map (stg_row (stg_tip b)) dst bc`
    by metis_tac[stg_map_compose] >>
  `?ab out. stg_compose a edge = SOME ab /\ stg_compose ab suffix = SOME out /\
    stg_compose a bc = SOME out` by metis_tac[stg_map_associative,SOME_11] >>
  `stg_original b bc = OPTION_BIND (stg_contract b) (λa. stg_compose a bc)` by metis_tac[] >>
  gvs[stg_original_def,stg_contract_def]
QED
Theorem stg_original_contract:
  !b suffix. stg_checked w b /\ stg_map (stg_row (stg_tip b)) dst suffix ==>
    stg_original b suffix = OPTION_BIND (stg_contract b) (λa. stg_compose a suffix)
Proof
  Induct >- simp[stg_original_def,stg_contract_def,stg_compose_def] >>
  rpt strip_tac >> irule stg_original_via >>
  gvs[stg_checked_def,stg_tip_def] >> metis_tac[]
QED
Theorem stg_original_identity:
  stg_checked w b ==> stg_original b NONE = stg_contract b
Proof
  strip_tac >>
  `stg_map (stg_row (stg_tip b)) (stg_row (stg_tip b)) NONE` by simp[stg_map_def] >>
  drule_all stg_original_contract >> simp[] >>
  Cases_on `stg_contract b` >> simp[] >> Cases_on `x` >> simp[stg_compose_def]
QED

Definition stg_shortcut_def:
  stg_shortcut b dst slots =
    STGVia (STGSeed (stg_first b) (stg_pick b)) dst slots
End

Triviality stg_provider_pick:
  !b. stg_checked w b ==> oEL (stg_pick b) (SND (stg_row (stg_first b))) = SOME w
Proof Induct >> simp[stg_checked_def,stg_first_def,stg_pick_def]
QED

(* The contracted edge can be replayed as a two-cut path. Its final address
   agrees with the last authored edge at the exact pick the provider supplied.
   The total map also transports any other occurrence in that same source row. *)
Theorem stg_shortcut_from_graph:
  stg_extract w approved graph (SUC i) i j = SOME b /\
  stg_map (stg_row (stg_tip b)) (stg_row dst) suffix ==>
  ?m k. stg_original b suffix = SOME m /\ stg_checked w (stg_shortcut b dst m) /\
    stg_pos suffix (stg_current b) = SOME k /\ stg_current (stg_shortcut b dst m) = k /\
    oEL k (SND (stg_row dst)) = SOME w /\
    !n v. oEL n (SND (stg_row (stg_first b))) = SOME v ==>
      ?l. stg_pos m n = SOME l /\ oEL l (SND (stg_row dst)) = SOME v
Proof
  strip_tac >>
  `stg_checked w b` by metis_tac[stg_extract_exact,stg_attested_sound] >>
  drule stg_contract_exact >> strip_tac >>
  `oEL (stg_pick b) (SND (stg_row (stg_first b))) = SOME w` by metis_tac[stg_provider_pick] >>
  `oEL (stg_current b) (SND (stg_row (stg_tip b))) = SOME w` by metis_tac[stg_current_valid] >>
  drule_all stg_map_compose >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  `?k. stg_pos suffix (stg_current b) = SOME k /\ oEL k (SND (stg_row dst)) = SOME w`
     by metis_tac[stg_map_at] >>
  `stg_pos out (stg_pick b) = SOME k` by
    (drule stg_pos_compose >> disch_then (qspec_then `stg_pick b` mp_tac) >> simp[]) >>
  `stg_original b suffix = SOME out` by
    (drule_all stg_original_contract >> simp[]) >>
  qexistsl_tac [`out`,`k`] >>
  simp[stg_shortcut_def,stg_checked_def,stg_current_def,stg_tip_def] >>
  metis_tac[stg_pos_slots,oEL_EQ_EL,stg_map_at,SOME_11]
QED
