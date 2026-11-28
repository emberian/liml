Theory replyExperimentCoverDecision
Ancestors
  replyExperimentCover replyExperimentCoverSource replyExperimentDepth
  replyExperimentSourceSearch replyExperimentPolicy
  replyAdaptiveCuts replyAdaptive replyProtocolObservation list pair pred_set option arithmetic

Triviality rec_open_origin:
  !d. rpo_at fs d = RPOOpen (RPOField a) ==> ?ds. d = SOME (RPOField a,ds)
Proof
  Cases >> simp[rpo_at_def] >> PairCases_on `x` >> simp[rpo_at_def,LET_THM] >>
  rw[] >> gvs[]
QED

(* The compiler's observable constants govern both history and admission:
   a read in this source language accepts every numerical reply. *)
Theorem rec_pin_covered:
  set (rec_support p) SUBSET set tags ==>
  rec_covered tags (rpa_pin G env (rec_compile p) past)
Proof
  rw[rec_covered_def,rpa_pin_def]
  >- (AP_TERM_TAC >> metis_tac[rec_history_classes])
  >> drule rec_open_origin >> strip_tac >> drule rec_field_address >> simp[]
QED

Triviality rec_finite_exact:
  rec_covered tags v /\ rec_covered tags w ==>
  ((!ms. EVERY (res_allowed (rec_alphabet tags)) ms ==>
      rpa_trace v (xs,fs) ms = rpa_trace w (ys,gs) ms) <=>
   rac_same v (xs,fs) w (ys,gs))
Proof
  disch_then (fn th => rewrite_tac[MATCH_MP rec_all_sends th,res_agree_def]) >>
  metis_tac[LESS_EQ_REFL]
QED

(* The cut on each side and its pinned prefix are independent. Neither a
   search budget nor an alphabet is supplied by the observer. *)
Definition rec_decide_def:
  rec_decide G vs p past xs fs H ws q other ys gs =
    res_source_shortest (rec_alphabet (rec_support p ++ rec_support q))
      G vs (rec_compile p) past xs fs H ws (rec_compile q) other ys gs
End

Theorem rec_decide_none:
  rec_decide G vs p past xs fs H ws q other ys gs = NONE <=>
  rac_same (rpa_pin G vs (rec_compile p) past) (xs,fs)
           (rpa_pin H ws (rec_compile q) other) (ys,gs)
Proof
  rewrite_tac[rec_decide_def,res_source_none] >>
  irule rec_finite_exact >> conj_tac >> irule rec_pin_covered >> simp[]
QED

Theorem rec_decide_adaptive:
  rec_decide G vs p past xs fs H ws q other ys gs = NONE <=>
  !plan hist.
    rpa_play (rpa_pin G vs (rec_compile p) past) (xs,fs) hist plan =
    rpa_play (rpa_pin H ws (rec_compile q) other) (ys,gs) hist plan
Proof
  rewrite_tac[rec_decide_none] >> eq_tac
  >- metis_tac[rac_strategies] >> metis_tac[rac_adaptive_exact]
QED

Theorem rec_decide_witness:
  rec_decide G vs p past xs fs H ws q other ys gs = SOME ms ==>
  EVERY (res_allowed (rec_alphabet (rec_support p ++ rec_support q))) ms /\
  rpa_sends ms <= red_bound G vs (rec_compile p) past xs H ws (rec_compile q) other ys /\
  rpa_trace (rpa_pin G vs (rec_compile p) past) (xs,fs) ms <>
  rpa_trace (rpa_pin H ws (rec_compile q) other) (ys,gs) ms
Proof
  rewrite_tac[rec_decide_def] >> disch_then (mp_tac o MATCH_MP res_source_witness) >>
  simp[]
QED

Triviality rec_pin_representatives:
  set (rec_support p) SUBSET set tags ==>
  rpa_trace (rpa_pin G env (rec_compile p) past) (xs,fs) ms =
  rpa_trace (rpa_pin G env (rec_compile p) past) (xs,fs) (MAP (rec_move tags) ms)
Proof
  strip_tac >> irule rec_trace_representatives >> simp[rec_pin_covered] >>
  irule LIST_REL_refl >> simp[rec_equal_def]
QED

Theorem rec_decide_minimum:
  rec_decide G vs p past xs fs H ws q other ys gs = SOME ms ==>
  !ns. rpa_trace (rpa_pin G vs (rec_compile p) past) (xs,fs) ns <>
       rpa_trace (rpa_pin H ws (rec_compile q) other) (ys,gs) ns ==>
       rpa_sends ms <= rpa_sends ns
Proof
  rewrite_tac[rec_decide_def] >> disch_then (strip_assume_tac o MATCH_MP res_source_witness) >>
  rpt strip_tac >> first_x_assum
    (qspec_then `MAP (rec_move (rec_support p ++ rec_support q)) ns` mp_tac) >>
  simp[rec_scripts] >>
  metis_tac[rec_pin_representatives,LIST_TO_SET_APPEND,SUBSET_UNION]
QED

Theorem rec_decide_adaptive_minimum:
  rec_decide G vs p past xs fs H ws q other ys gs = SOME ms ==>
  !plan hist.
    rpa_play (rpa_pin G vs (rec_compile p) past) (xs,fs) hist plan <>
    rpa_play (rpa_pin H ws (rec_compile q) other) (ys,gs) hist plan ==>
    rpa_sends ms <=
    rpa_sends (rpa_choices (rpa_pin G vs (rec_compile p) past) (xs,fs) hist plan)
Proof
  strip_tac >> drule rec_decide_minimum >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] res_realized_path]
QED
