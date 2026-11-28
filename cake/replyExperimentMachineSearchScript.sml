Theory replyExperimentMachineSearch
Ancestors replyExperimentMachine replyExperimentSourceSearch replyExperimentPolicy
          replyAdaptive list option pair

Datatype:
  rem_verdict = REMUnavailable bool bool | REMSame | REMApart (rpa_move list)
End

(* Caller inputs are two ordinary receiver archives, their own current
   cuts and a shared send menu. All donations remain available. The two
   flags label which subjects failed flight decoding or current funding. *)
Definition rem_compare_def:
  rem_compare menu left fs right gs =
    case (rem_read left fs, rem_read right gs) of
       (SOME(G,env,p,past,r),SOME(H,ws,q,prior,s)) =>
         (case res_source_shortest menu G env p past [] fs H ws q prior [] gs of
            NONE => REMSame | SOME moves => REMApart moves)
     | (l,h) => REMUnavailable (IS_NONE l) (IS_NONE h)
End

Theorem rem_unavailable:
  rem_compare menu left fs right gs = REMUnavailable old new <=>
    (rem_read left fs = NONE \/ rem_read right gs = NONE) /\
    (old <=> rem_read left fs = NONE) /\ (new <=> rem_read right gs = NONE)
Proof
  Cases_on `rem_read left fs` >> Cases_on `rem_read right gs` >>
  TRY (PairCases_on `x`) >> TRY (PairCases_on `x'`) >> simp[rem_compare_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem rem_compare_policy_exact:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) ==>
  (rem_compare menu left fs right gs = REMSame <=>
   !plan hist screens. EVERY (λchoose. !seen. res_allowed menu (choose seen)) plan ==>
     (rem_play r left ([],fs) hist plan screens <=> rem_play s right ([],gs) hist plan screens))
Proof
  strip_tac >>
  `(rem_compare menu left fs right gs = REMSame <=>
    res_source_shortest menu G env p past [] fs H ws q prior [] gs = NONE)` by
    (simp[rem_compare_def] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[res_source_policies] >> metis_tac[rem_read_play]
QED

Definition rem_separates_def:
  rem_separates r left fs s right gs moves <=>
    ?ls rs. rem_tape r left ([],fs) moves ls /\ rem_tape s right ([],gs) moves rs /\ ls <> rs
End

Triviality rem_separates_at:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) ==>
  (rem_separates r left fs s right gs moves <=>
   rpa_trace (rpa_pin G env p past) ([],fs) moves <> rpa_trace (rpa_pin H ws q prior) ([],gs) moves)
Proof simp[rem_separates_def] >> metis_tac[rem_read_tape]
QED

Theorem rem_compare_minimum:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) /\
  rem_compare menu left fs right gs = REMApart moves ==>
    EVERY (res_allowed menu) moves /\ rem_separates r left fs s right gs moves /\
    !other. EVERY (res_allowed menu) other /\ rem_separates r left fs s right gs other ==>
            rpa_sends moves <= rpa_sends other
Proof
  strip_tac >>
  `res_source_shortest menu G env p past [] fs H ws q prior [] gs = SOME moves` by
    (qpat_x_assum `rem_compare _ _ _ _ _ = _` mp_tac >> simp[rem_compare_def,AllCaseEqs()]) >>
  drule res_source_witness >> metis_tac[rem_separates_at]
QED

Theorem rem_compare_adaptive_minimum:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) /\
  rem_compare menu left fs right gs = REMApart moves /\
  rem_play r left ([],fs) hist plan ls /\ rem_play s right ([],gs) hist plan rs /\ ls <> rs /\
  EVERY (res_allowed menu) (rpa_choices (rpa_pin G env p past) ([],fs) hist plan) ==>
    rpa_sends moves <= rpa_sends (rpa_choices (rpa_pin G env p past) ([],fs) hist plan)
Proof
  strip_tac >>
  `res_source_shortest menu G env p past [] fs H ws q prior [] gs = SOME moves` by
    (qpat_x_assum `rem_compare _ _ _ _ _ = _` mp_tac >> simp[rem_compare_def,AllCaseEqs()]) >>
  drule res_source_adaptive_minimum >> simp[LET_THM] >> metis_tac[rem_read_play]
QED
