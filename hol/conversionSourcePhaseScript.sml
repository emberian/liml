Theory conversionSourcePhase
Ancestors
  conversionSourceFrame conversionSourceFrameErasure dependentFrameCapture
  dependentFrameHandoff dependentFrameKey dependentFrameWarrant openImage
  list option pair sum arithmetic

(* An exclusion on a terminal tag describes the raw result of a particular
   action. Other terminal producers can legitimately have different tags. *)
Datatype:
  ctp_class = CTPOpen | CTPCaptured | CTPIssued | CTPTerminal (num option)
End

Definition ctp_matches_def:
  (ctp_matches CTPOpen f <=> f.sdf_phase = SDFOpen) /\
  (ctp_matches CTPCaptured f <=>
     ?n tape. f.sdf_phase = SDFCaptured n tape /\ LENGTH tape = n) /\
  (ctp_matches CTPIssued f <=>
     ?n tape. f.sdf_phase = SDFIssued n tape /\ LENGTH tape = n + 6 /\
              f.sdf_req.sdf_reply = 0) /\
  (ctp_matches (CTPTerminal ex) f <=>
     ?out. f.sdf_phase = SDFTerminal out /\
           !v. ex = SOME v ==> oi_fetch out 0 <> SOME v)
End

Definition ctp_next_def:
  ctp_next c op =
    case (c,op) of
      (CTPOpen,SDFCapture n) => SOME [CTPCaptured; CTPTerminal (SOME 5)]
    | (CTPCaptured,SDFIssue g) => SOME [CTPIssued; CTPTerminal (SOME 7)]
    | (CTPCaptured,SDFReload g) => SOME [CTPTerminal NONE]
    | (CTPIssued,SDFReturn a) => SOME [CTPTerminal NONE]
    | _ => NONE
End

Definition ctp_tag_def:
  ctp_tag CTPOpen k v = SOME F /\
  ctp_tag CTPCaptured k v = (if k = 0 then SOME (v = 5) else NONE) /\
  ctp_tag CTPIssued k v = (if k = 0 then SOME (v = 7) else NONE) /\
  ctp_tag (CTPTerminal ex) k v = (if k = 0 /\ ex = SOME v then SOME F else NONE)
End

Theorem ctp_tags:
  ctp_matches c frame /\ ctp_tag c k v = SOME b ==>
  ((sdf_read frame k = SOME v) = b)
Proof
  Cases_on `c` >>
  simp[ctp_matches_def,ctp_tag_def,sdf_read_def,sdf_words_def,oi_fetch_def] >>
  rw[] >> gvs[sdf_words_def,oi_fetch_def] >> metis_tac[]
QED

Triviality ctp_capture_size:
  sdf_raw 0 n [] fs q a = 5::xs ==> LENGTH xs = n
Proof
  simp[sdf_raw_def,df_capture_exact,df_cut_def] >>
  rpt strip_tac >> gvs[df_prefix_length]
QED

Triviality ctp_issue_size:
  sdf_raw 2 n tape fs q a = 7::xs ==> LENGTH xs = 6
Proof
  simp[sdf_raw_def,df_issue_iff] >> rpt strip_tac >> gvs[df_offer_def,LET_THM]
QED

Theorem ctp_capture:
  ctp_matches CTPCaptured (sdf_apply 0 n [] fs q a) \/
  ctp_matches (CTPTerminal (SOME 5)) (sdf_apply 0 n [] fs q a)
Proof
  Cases_on `sdf_raw 0 n [] fs q a` >>
  simp[ctp_matches_def,sdf_apply_def,sdf_record_def,oi_fetch_def] >>
  IF_CASES_TAC >> gvs[oi_fetch_def] >> metis_tac[ctp_capture_size]
QED

Theorem ctp_issue:
  LENGTH tape = n ==>
  ctp_matches CTPIssued (sdf_apply 2 n tape fs q a) \/
  ctp_matches (CTPTerminal (SOME 7)) (sdf_apply 2 n tape fs q a)
Proof
  Cases_on `sdf_raw 2 n tape fs q a` >-
    simp[sdf_apply_def,ctp_matches_def,sdf_record_def,oi_fetch_def] >>
  Cases_on `h = 7` >> gvs[sdf_apply_def,ctp_matches_def,sdf_record_def,oi_fetch_def] >>
  imp_res_tac ctp_issue_size >> simp[]
QED

Triviality ctp_finished:
  act <> 0 /\ act <> 2 ==> ctp_matches (CTPTerminal NONE) (sdf_apply act n tape fs q a)
Proof
  strip_tac >> Cases_on `sdf_raw act n tape fs q a` >>
  simp[ctp_matches_def,sdf_apply_def,sdf_record_def]
QED

Theorem ctp_act:
  ctp_matches c origin /\ ctp_next c op = SOME ds ==>
  ?f. sdf_act live origin op = INR f /\ ?d. MEM d ds /\ ctp_matches d f
Proof
  Cases_on `c` >> Cases_on `op` >> simp[ctp_next_def] >> rpt strip_tac >>
  gvs[] >> fs[ctp_matches_def] >> simp[sdf_act_def,sdf_drive_def] >>
  metis_tac[ctp_capture,ctp_issue,
    SIMP_RULE (srw_ss()) [ctp_matches_def] (Q.INST [`act` |-> `1`] ctp_finished),
    SIMP_RULE (srw_ss()) [ctp_matches_def] (Q.INST [`act` |-> `3`] ctp_finished)]
QED

(* Every committed successor under the retry policy is also the original
   typed successor. Refusals expose their native words to the scheduler. *)
Theorem ctp_retry:
  ctp_matches c origin /\ ctp_next c op = SOME ds /\ sdf_retry_act live origin op = INR f ==>
  ?d. MEM d ds /\ ctp_matches d f
Proof
  simp[sdf_retry_accept] >> metis_tac[ctp_act,INR_11]
QED
