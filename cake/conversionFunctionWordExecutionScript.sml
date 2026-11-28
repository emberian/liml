Theory conversionFunctionWordExecution
Ancestors
  conversionFunctionRepresentation conversionFunctionAdmission conversionFunctionCodec conversionFunctionValue
  conversionFunctionExecutionNative conversionFunctionPayload conversionFunctionPackageTotal
  conversionFunctionPackageTyping conversionFunctionPackage conversionFunctionLink
  conversionFunctionLinkSyntax conversionFunction conversionScriptTypedExecution
  conversionScriptWire conversionScriptPacket conversionScriptFrame conversionScriptMap
  conversionScriptRefinement conversionSourceFrameErasure conversionSourceFrame
  conversionSourceCode conversionSource list option pair arithmetic combin

(* Live history is supplied by the caller. The only additional frames used
   to make this command are those actually recovered from the result words. *)
Definition fcw_script_packet_def:
  fcw_script_packet fs live fuel ws =
    case fcw_receive ws of
      SOME (FCScriptTy,pool,FCCode tree) =>
        let code = csc_compile (cfl_link (LENGTH live) (LENGTH pool) tree);
            st = cfl_raw live pool [] fuel in
        if live ≠ [] ∧ csw_admit 0 code st then SOME (33::csw_packet fs 0 code st)
        else NONE
    | _ => NONE
End

Triviality fcw_attached_frames:
  MAP cst_frame (sdf_attach fs live) = MAP cst_frame live
Proof Cases_on `live` >> simp[sdf_attach_def,cst_frame_def]
QED

Triviality fcw_initial_state:
  csm_state cst_frame cst_action (cfe_initial fs live pool fuel) =
    cfl_raw (MAP cst_frame live) (MAP cst_frame pool) [] fuel
Proof simp[csm_state_def,cfe_initial_def,cfl_raw_def,fcw_attached_frames]
QED

Triviality fcw_initial_ok:
  live ≠ [] ∧ EVERY cst_ok live ∧ EVERY cst_ok pool ⇒
  csw_state_ok (cfl_raw (MAP cst_frame live) (MAP cst_frame pool) [] fuel)
Proof
  rw[csw_state_ok_def,cfl_raw_def,csw_path_ok_def,EVERY_APPEND,EVERY_MAP,
     EVERY_MEM,csw_valid_frame_def,NULL_EQ] >> gvs[MEM_MAP] >> metis_tac[cst_fields,IS_SOME_DEF]
QED

Theorem fcw_script_packet_encoded:
  fcp_well (pool,FCCode tree) FCScriptTy ∧
  live ≠ [] ∧ EVERY cst_ok live ∧ EVERY cst_ok pool ⇒
  fcw_script_packet fs (MAP cst_frame live) fuel
      (fcw_package cst_frame cst_action (pool,FCCode tree)) =
  if cfe_actions tree then SOME (cfe_packet fs live pool fuel tree) else NONE
Proof
  strip_tac >>
  `fcw_receive (fcw_package cst_frame cst_action (pool,FCCode tree)) =
    SOME (FCScriptTy,MAP cst_frame pool,fcm_value cst_action (FCCode tree))`
    by simp[fcw_receive_encoded_package] >>
  simp[fcw_script_packet_def,fcm_value_def,fcm_link,cfe_code_def,cfe_packet_def,
       fcw_initial_state,csw_compiled_admit,fcw_initial_ok,cst_compiled_source_ok,
       cfe_link_actions]
QED

Triviality fcw_well_script:
  fcp_well (pool,v) FCScriptTy ⇒ ∃t. v = FCCode t
Proof Cases_on `v` >> simp[fcp_well_def,fc_value_type_def,AllCaseEqs()]
QED

(* One staging bound works for all larger budgets. The bytes returned by
   higher-order application supply the exact worker packet. The worker's
   receipt includes the result PC, full history, trace and residual code. *)
Theorem translated_fcw_encoded_call:
  fcp_well (fp,f) (FCArrow A FCScriptTy) ∧ fcp_well (xp,x) A ∧
  live ≠ [] ∧ EVERY cst_ok live ∧ EVERY cst_ok (fp ++ xp) ⇒
  ∃k tree result.
    fcp_apply (fp,f) (xp,x) (fp ++ xp,FCCode tree) ∧
    result = fcw_package cst_frame cst_action (fp ++ xp,FCCode tree) ∧
    (∀j. k ≤ j ⇒ fcw_apply_words j (fcw_package cst_frame cst_action (fp,f))
                                   (fcw_package cst_frame cst_action (xp,x)) = SOME result) ∧
    (if cfe_actions tree then
       ∃packet. fcw_script_packet fs (MAP cst_frame live) fuel result = SOME packet ∧
                cfe_receipt fs live (fp ++ xp) fuel tree packet
     else fcw_script_packet fs (MAP cst_frame live) fuel result = NONE)
Proof
  strip_tac >> drule_all fcp_received_total >> strip_tac >>
  drule fcw_well_script >> strip_tac >> gvs[] >>
  `cfl_scoped (LENGTH (fp ++ xp)) t` by fs[fcp_well_def,fcp_value_ok_def] >>
  `∀j. fcw_apply_words j (fcw_package cst_frame cst_action (fp,f))
                         (fcw_package cst_frame cst_action (xp,x)) =
       OPTION_MAP (fcw_package cst_frame cst_action) (fcp_run j (fp,f) (xp,x))`
    by (gen_tac >> irule fcw_encoded_application >> metis_tac[]) >>
  qexistsl_tac [`k`,`t`] >>
  simp[] >> Cases_on `cfe_actions t` >>
  simp[fcw_script_packet_encoded,translated_cfe_link]
QED
