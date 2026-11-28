Theory conversionScriptSource
Ancestors
  conversionScriptRefinement conversionScriptMap conversionSourceCode conversionScriptFrame conversionScriptShape
  conversionSource conversionSourceFrameErasure conversionSourceFrame dependentFrameService
  dependentFrameWords requestGrowthWire list option pair sum arithmetic

Theorem cst_valid_success:
  cst_ok origin /\ cst_action_ok op /\ sdf_retry_act live origin op = INR next ==>
  cst_ok next /\ next.sdf_facts = live.sdf_facts
Proof
  Cases_on `origin.sdf_phase` >> Cases_on `op` >>
  gvs[cst_retry_check,sdf_act_def,sdf_drive_def,cst_ok_def,cst_action_ok_def,cst_op_def,
      csw_operation_ok_def,cst_stage_ok_def] >>
  TRY (Cases_on `s` >> fs[cst_overlay_def,sdf_grow_def,csw_operation_ok_def]) >>
  strip_tac >> imp_res_tac cst_good_apply >> gvs[cst_ok_def] >> metis_tac[]
QED

(* Wrong phase calls never reach a native effect or spend historical facts. *)
Triviality cst_route_refused:
  csw_typed_route fs mark body op = NONE /\ csw_operation_ok op ==>
  csw_act fs live (mark::body) (csw_encode_op op) = INL [2]
Proof rw[csw_act_def,csw_route_def] >> gvs[]
QED

val checked_growth = SIMP_RULE (srw_ss()) [cst_serve_def,sdf_grow_def]
  (Q.INST [`q` |-> `sdf_grow (SDFGrow m j more rows joins) q`] cst_serve_checked);

Theorem cst_step:
  cst_ok origin /\ cst_action_ok op ==>
  csw_act live.sdf_facts raw (cst_frame origin) (cst_action op) =
    SUM_MAP I cst_frame (sdf_retry_act live origin op)
Proof
  Cases_on `origin.sdf_phase` >> Cases_on `op` >>
  rw[cst_ok_def,cst_stage_ok_def,cst_action_ok_def,cst_action_def,cst_op_def,
     cst_retry_check,sdf_act_def,sdf_drive_def,cst_frame_def,cst_image_def,cst_body_def] >>
  TRY (Cases_on `s` >> fs[sdf_grow_def,cst_overlay_def,csw_operation_ok_def]) >>
  gvs[cst_route_refused,csw_typed_route_def,csw_operation_ok_def] >>
  simp[csw_growth_issue,csw_growth_reopen,checked_growth] >>
  simp[csw_encode_op_def, csw_capture, csw_reopen, csw_issue, csw_return,
       Excl "csw_decode_encode"] >>
  gvs[GSYM cst_serve_def,cst_serve_checked]
QED

Theorem cst_workers:
  csm_workers cst_ok (λf. f.sdf_facts = fs) cst_action_ok cst_frame cst_action
              sdf_read sdf_retry_act csw_read (csw_act fs)
Proof simp[csm_workers_def] >> metis_tac[cst_step,cst_read,cst_valid_success]
QED

(* The source branch, both sides of its action trace, the precise refusal,
   and the unused fuel survive conversion to executable word operations. *)
Theorem cst_eval:
  csm_program_ok cst_action_ok p /\ csm_state_ok cst_ok (λf. f.sdf_facts = fs) st ==>
  cs_eval csw_read (csw_act fs) (csm_program cst_action p) (csm_state cst_frame cst_action st) =
    csm_result cst_frame cst_action (cs_eval sdf_read sdf_retry_act p st)
Proof metis_tac[cst_workers,csm_eval]
QED

Theorem cst_compiled:
  csm_program_ok cst_action_ok p /\ csm_state_ok cst_ok (λf. f.sdf_facts = fs) st ==>
  csc_run csw_read (csw_act fs) (csc_compile (csm_program cst_action p))
    (csm_state cst_frame cst_action st) =
    csm_result cst_frame cst_action (cs_exec sdf_read sdf_retry_act (cs_compile p) st)
Proof simp[csc_compile_exact,cs_compile_exact,cst_eval]
QED
