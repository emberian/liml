Theory conversionScriptRefinement
Ancestors
  conversionScriptFrame conversionScriptShape conversionSourceFrameErasure
  conversionSourceFrame dependentFrameService dependentFrameWords requestGrowthWire
  list option pair sum arithmetic

Definition cst_body_def:
  cst_body n wit q =
    df_frame n wit q.sdf_mode q.sdf_selected q.sdf_old q.sdf_fresh q.sdf_donors
      q.sdf_seams q.sdf_env q.sdf_start q.sdf_pre q.sdf_post q.sdf_lhs q.sdf_rhs
      q.sdf_warrant q.sdf_reply q.sdf_type
End

Definition cst_image_def:
  cst_image q SDFOpen = 8 :: rg_packet q.sdf_mode q.sdf_selected q.sdf_old q.sdf_fresh
      q.sdf_donors q.sdf_seams [] q.sdf_env q.sdf_start q.sdf_pre q.sdf_post
      q.sdf_lhs q.sdf_rhs q.sdf_warrant q.sdf_reply q.sdf_type /\
  cst_image q (SDFCaptured n wit) = 5 :: cst_body n wit q /\
  cst_image q (SDFIssued n wit) = 7 :: cst_body n wit q /\
  cst_image q (SDFTerminal out) = out
End

Definition cst_frame_def:
  cst_frame f = cst_image f.sdf_req f.sdf_phase
End

Definition cst_overlay_def:
  cst_overlay flight SDFKeep = (if flight then CSWIssue else CSWReopen) /\
  cst_overlay flight (SDFGrow m sel fresh donors seams) =
    CSWGrow flight m sel fresh donors seams
End

Definition cst_op_def:
  cst_op (SDFCapture n) = CSWCapture n /\
  cst_op (SDFReload g) = cst_overlay F g /\
  cst_op (SDFIssue g) = cst_overlay T g /\
  cst_op (SDFReturn a) = CSWReturn a
End

Definition cst_action_def:
  cst_action a = csw_encode_op (cst_op a)
End

Definition cst_stage_ok_def:
  cst_stage_ok q SDFOpen = T /\
  cst_stage_ok q (SDFCaptured n wit) = (n <> 0 /\ LENGTH wit = n) /\
  cst_stage_ok q (SDFIssued n wit) = (n <> 0 /\ LENGTH wit = n + 6 /\ q.sdf_reply = 0) /\
  cst_stage_ok q (SDFTerminal out) = (?data. out = 1::data /\ (data = [] \/ LENGTH data = 9))
End

Definition cst_ok_def:
  cst_ok f <=> f.sdf_req.sdf_mode <= 2 /\ cst_stage_ok f.sdf_req f.sdf_phase
End

Theorem cst_fields:
  cst_ok f ==> csw_fields (cst_frame f) = SOME (sdf_words f.sdf_phase)
Proof
  Cases_on `f.sdf_phase` >>
  rw[cst_ok_def,cst_frame_def,cst_image_def,cst_body_def,cst_stage_ok_def,sdf_words_def] >>
  gvs[csw_fields_def]
QED

Theorem cst_read:
  cst_ok f ==> csw_read (cst_frame f) i = sdf_read f i
Proof simp[csw_read_def,sdf_read_def,cst_fields]
QED

(* This response belongs to exactly the same service called by opcodes 28
   and 29. Source fields are rendered before a receiving vat checks the cut. *)
Definition cst_serve_def:
  cst_serve ph n wit fs q a =
    df_serve ph n wit q.sdf_mode q.sdf_selected q.sdf_old q.sdf_fresh q.sdf_donors
      q.sdf_seams fs q.sdf_env q.sdf_start q.sdf_pre q.sdf_post q.sdf_lhs
      q.sdf_rhs q.sdf_warrant a q.sdf_type
End

Theorem cst_apply_frame:
  (ph = 0 ==> a = q.sdf_reply) ==>
  cst_serve ph n wit fs q a = cst_frame (sdf_apply ph n wit fs q a)
Proof
  rw[cst_serve_def,df_serve_def,sdf_apply_def,sdf_raw_def,LET_THM] >>
  BasicProvers.every_case_tac >>
  gvs[cst_frame_def,sdf_record_def,cst_image_def,cst_body_def]
QED

Triviality stage_capture:
  sdf_raw ph n wit fs q a = 5::rest ==> ph = 0 /\ n <> 0 /\ LENGTH rest = n
Proof simp[sdf_raw_def] >> metis_tac[csw_raw_capture]
QED
Triviality stage_issue:
  sdf_raw ph n wit fs q a = 7::rest ==>
  ph = 2 /\ n <> 0 /\ LENGTH wit = n /\ LENGTH rest = 6
Proof simp[sdf_raw_def] >> metis_tac[csw_raw_issue]
QED
Triviality stage_terminal:
  sdf_raw ph n wit fs q a = 1::rest ==> rest = [] \/ LENGTH rest = 9
Proof simp[sdf_raw_def] >> metis_tac[csw_raw_terminal]
QED

Definition cst_result_ok_def:
  cst_result_ok f <=>
    (cst_ok f /\ f.sdf_phase <> SDFOpen) \/
    ?ws. f.sdf_phase = SDFTerminal ws /\ ~sdf_commits ws
End

Theorem cst_apply_result:
  q.sdf_mode <= 2 ==> cst_result_ok (sdf_apply ph n wit fs q a)
Proof
  rw[sdf_apply_def,LET_THM] >> Cases_on `sdf_raw ph n wit fs q a` >>
  simp[cst_result_ok_def,cst_ok_def,cst_stage_ok_def,sdf_record_def,sdf_commits_def] >>
  Cases_on `h = 5` >> gvs[] >- (imp_res_tac stage_capture >>
    simp[cst_result_ok_def,cst_ok_def,sdf_record_def,cst_stage_ok_def]) >>
  Cases_on `h = 7` >> gvs[] >- (imp_res_tac stage_issue >>
    simp[cst_result_ok_def,cst_ok_def,sdf_record_def,cst_stage_ok_def]) >>
  simp[cst_result_ok_def,cst_ok_def,sdf_record_def,cst_stage_ok_def,sdf_commits_def] >>
  metis_tac[stage_terminal]
QED

Definition cst_check_def:
  cst_check f = if sdf_commits (sdf_words f.sdf_phase) then INR f
                else INL (sdf_words f.sdf_phase)
End

Triviality cst_refused:
  !ws. ~sdf_commits ws ==> csw_classify ws = INL ws
Proof Cases >> rw[sdf_commits_def,csw_classify_def] >> gvs[]
QED

Theorem cst_classified:
  cst_result_ok f ==>
  csw_classify (cst_frame f) = SUM_MAP I cst_frame (cst_check f)
Proof
  rw[cst_result_ok_def] >>
  Cases_on `f.sdf_phase` >>
  fs[cst_ok_def,cst_stage_ok_def,cst_frame_def,cst_image_def,cst_body_def,
     cst_check_def,sdf_words_def,sdf_commits_def,csw_valid_frame_def,csw_classify_def] >>
  gvs[csw_classify_def,csw_valid_frame_def,csw_fields_def] >>
  BasicProvers.every_case_tac >> gvs[sdf_commits_def,csw_classify_def,cst_refused]
QED

Theorem cst_serve_checked:
  q.sdf_mode <= 2 /\ (ph = 0 ==> a = q.sdf_reply) ==>
  csw_classify (cst_serve ph n wit fs q a) =
    SUM_MAP I cst_frame (cst_check (sdf_apply ph n wit fs q a))
Proof metis_tac[cst_classified,cst_apply_frame,cst_apply_result]
QED

Theorem cst_retry_check:
  sdf_retry_act live origin op =
    case sdf_act live origin op of INL _ => INL [2] | INR f => cst_check f
Proof simp[sdf_retry_act_def,cst_check_def,LET_THM]
QED

Triviality cst_commit_ok:
  cst_result_ok f /\ sdf_commits (sdf_words f.sdf_phase) ==> cst_ok f
Proof rw[cst_result_ok_def] >> gvs[sdf_words_def]
QED

Triviality cst_apply_facts:
  (sdf_apply ph n wit fs q a).sdf_facts = fs
Proof simp[sdf_apply_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[sdf_record_def]
QED

Theorem cst_good_apply:
  q.sdf_mode <= 2 /\ cst_check (sdf_apply ph n wit fs q a) = INR f ==>
  cst_ok f /\ f.sdf_facts = fs
Proof
  rw[cst_check_def] >> gvs[cst_apply_facts] >> metis_tac[cst_apply_result,cst_commit_ok]
QED

Definition cst_action_ok_def:
  cst_action_ok a <=> csw_operation_ok (cst_op a)
End

