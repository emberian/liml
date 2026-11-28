Theory conversionSourceTypedResume
Ancestors
  conversionSourceTyping conversionSourcePhase conversionSourceAdmission
  conversionSourceFrameErasure conversionSourceFrame conversionSourceResume
  conversionSource list option pair sum

(* Validate a carried derivation's input context. Import the exact
   negative tag an earlier branch learned about a terminal result. *)
Definition cty_accept_class_def:
  cty_accept_class c f =
    (ctp_classify_at (case c of CTPTerminal ex => ex | _ => NONE) f = SOME c)
End

Theorem cty_accept_class_exact:
  cty_accept_class c f <=> ctp_matches c f
Proof Cases_on `c` >> simp[cty_accept_class_def,ctp_classify_at_exact]
QED

Definition cty_validate_def:
  cty_validate ctx st code <=>
    LIST_REL cty_accept_class ctx st.cs_history /\ cty_check ctx code
End

Theorem cty_validate_exact:
  cty_validate ctx st code <=> LIST_REL ctp_matches ctx st.cs_history /\ cty_check ctx code
Proof
  `cty_accept_class = ctp_matches` by simp[FUN_EQ_THM,cty_accept_class_exact] >>
  simp[cty_validate_def]
QED

Triviality cty_uncommitted_history:
  cs_step act ph op st = (status,next) /\ status <> CSOK ==>
  next.cs_history = st.cs_history
Proof
  simp[cs_step_def] >> BasicProvers.every_case_tac >> rw[LET_THM] >> gvs[]
QED

Theorem cty_residual:
  !code ctx st status next rest. cty_model act bad good /\ cty_validate ctx st code /\
    csr_drive sdf_read act code st = (status,next,rest) ==>
    ?new_ctx. cty_validate new_ctx next rest
Proof
  Induct >> fs[cty_validate_exact] >> simp[cty_check_def,csr_drive_def] >- metis_tac[] >-
    (rpt gen_tac >> Cases_on `cs_at c0 ctx` >> simp[] >>
     Cases_on `ctp_next x a` >> simp[EVERY_MEM] >>
     Cases_on `cs_step act c0 a st` >> simp[] >>
     IF_CASES_TAC >> simp[] >> strip_tac >-
       (drule_all cty_at >> strip_tac >> drule_all cty_step >> gvs[] >>
        strip_tac >> gvs[] >> first_x_assum irule >> metis_tac[LIST_REL_def]) >>
     gvs[] >> qexists_tac `ctx` >> simp[cty_check_def,EVERY_MEM] >>
     metis_tac[cty_uncommitted_history]) >>
  rpt gen_tac >> Cases_on `cs_at c1 ctx` >> simp[] >> strip_tac >>
  drule_all cty_at >> strip_tac >> fs[cs_condition_def] >>
  Cases_on `ctp_tag x n0 n` >> gvs[] >> imp_res_tac ctp_tags >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem cty_match_image:
  sdf_image a = sdf_image b ==> (ctp_matches c a = ctp_matches c b)
Proof Cases_on `c` >> simp[sdf_image_def,ctp_matches_def]
QED

Triviality cty_match_archive:
  !ctx xs ys. LIST_REL ctp_matches ctx xs /\ MAP sdf_image xs = MAP sdf_image ys ==>
    LIST_REL ctp_matches ctx ys
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `xs` >> Cases_on `ys` >>
  simp[] >> metis_tac[cty_match_image]
QED

Triviality cty_attach_image:
  !hs. MAP sdf_image (sdf_attach fs (MAP sdf_unpack (MAP sdf_image hs))) = MAP sdf_image hs
Proof
  Induct >> simp[sdf_attach_def,sdf_unpack_def,sdf_image_def,sdf_record_def] >>
  Cases_on `hs` >> gvs[sdf_attach_def,sdf_unpack_def,sdf_image_def,sdf_record_def]
QED

Theorem cty_validate_restored:
  cty_validate ctx st code ==>
  cty_validate ctx (sdf_restore fs (sdf_snapshot (csr_credit n st))) code
Proof
  simp[cty_validate_exact,sdf_restore_def,sdf_snapshot_def] >>
  metis_tac[cty_match_archive,cty_attach_image]
QED

Theorem cty_residual_regraft:
  cty_model act bad good /\ cty_validate ctx st code /\
  csr_drive sdf_read act code st = (status,next,rest) ==>
  ?ds. !fs credit. cty_validate ds (sdf_restore fs (sdf_snapshot (csr_credit credit next))) rest
Proof metis_tac[cty_residual,cty_validate_restored]
QED

Theorem cty_admitted_retry_regraft:
  cty_admit st.cs_history p /\
  csr_drive sdf_read (cty_retry sender) (cs_compile p) st = (status,next,rest) ==>
  ?ds. !fs credit receiver.
    let restored = sdf_restore fs (sdf_snapshot (csr_credit credit next)) in
    cty_validate ds restored rest /\
    cty_walk (cty_retry receiver) (K F) cty_legal rest restored
Proof
  strip_tac >> imp_res_tac cty_admit_typed >>
  `cty_validate ctx st (cs_compile p)` by fs[cty_validate_exact,cty_source_def] >>
  `?ds. !fs credit. cty_validate ds (sdf_restore fs (sdf_snapshot (csr_credit credit next))) rest`
    by metis_tac[cty_residual_regraft,cty_retry_model] >>
  qexists_tac `ds` >> simp[LET_THM] >>
  metis_tac[cty_validate_exact,cty_sound,cty_retry_model]
QED
