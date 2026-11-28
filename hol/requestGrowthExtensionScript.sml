Theory requestGrowthExtension
Ancestors
  requestGrowth requestGrowthLaws requestGrowthCover requestGrowthReceipt
  requestGrowthSeam requestTicketMoveLaws requestTicketMove requestTransport
  residentConvertedReduction residentConvertedTyping residentReduction residentChecker
  list alist pair option

(* Status 1 or 3 means the owner's planner has accepted all the evidence
   currently present. A missing donor can still reveal a bad seam. *)
Definition rg_partial_def:
  rg_partial status <=> status = [1n] \/ ?holes. status = 3::holes
End

Triviality rge_plan_status:
  rg_partial (rg_plan body ok old fresh ds ss) <=>
  EVERY (\b. body (SND (SND b))) (old ++ ds) /\
  EVERY (rg_agrees ok old ds) ss
Proof
  simp[rg_partial_def,rg_plan_ready,rg_plan_missing] >> metis_tac[]
QED

Triviality rge_agrees_append:
  (!k. MEM k (MAP FST ds) ==> ~MEM k (MAP FST es)) ==>
  (rg_agrees ok old (ds ++ es) s <=>
   rg_agrees ok old ds s /\ rg_agrees ok old es s)
Proof
  strip_tac >> simp[rg_agrees_def,ALOOKUP_APPEND] >>
  Cases_on `ALOOKUP ds (SND s)` >> simp[] >>
  `ALOOKUP es (SND s) = NONE` by metis_tac[ALOOKUP_NONE,NOT_SOME_NONE] >>
  simp[]
QED

(* Independent vats can validate disjoint pieces against the same frozen
   old shore. The owner can complete exactly when both pieces are locally
   admissible and their union covers every declared target. *)
Theorem rg_disjoint_plan_glue:
  (!k. MEM k (MAP FST ds) ==> ~MEM k (MAP FST es)) ==>
  ((rg_plan body ok old fresh (ds ++ es) ss = [1]) <=>
   rg_partial (rg_plan body ok old fresh ds ss) /\
   rg_partial (rg_plan body ok old fresh es ss) /\
   !k. MEM k fresh ==> MEM k (MAP FST ds) \/ MEM k (MAP FST es))
Proof
  strip_tac >>
  simp[rg_plan_ready,rge_plan_status,rg_missing_empty,EVERY_MEM] >>
  metis_tac[rge_agrees_append]
QED

Triviality rge_shape_append:
  (!k. MEM k (MAP FST ds) ==> ~MEM k (MAP FST es)) ==>
  (rg_shape old fresh (ds ++ es) ss <=>
   rg_shape old fresh ds ss /\ rg_shape old fresh es ss)
Proof
  simp[rg_shape_def,ALL_DISTINCT_APPEND,EVERY_MEM] >> metis_tac[]
QED

(* This is the external planning entry point. Invalid declarations fail on
   both sides, and the partial statuses come from the two real planners. *)
Theorem rg_disjoint_run_glue:
  (!k. MEM k (MAP FST ds) ==> ~MEM k (MAP FST es)) ==>
  ((rg_run 0 key old fresh (ds ++ es) ss fs vs start pre post l r w a B = [1]) <=>
   rg_partial (rg_run 0 key old fresh ds ss fs vs start pre post l r w a B) /\
   rg_partial (rg_run 0 key old fresh es ss fs vs start pre post l r w a B) /\
   !k. MEM k fresh ==> MEM k (MAP FST ds) \/ MEM k (MAP FST es))
Proof
  strip_tac >> simp[rg_run_def,LET_THM,rge_shape_append] >>
  Cases_on `rg_keys fs vs l r B` >> simp[rg_partial_def] >>
  Cases_on `rg_shape old fresh ds ss` >> Cases_on `rg_shape old fresh es ss` >>
  simp[rg_partial_def,rg_disjoint_plan_glue]
QED

Triviality rge_selected_seams:
  ALOOKUP ds k = ALOOKUP es k ==>
  ((\s. SND s <> k \/ rg_agrees ok old ds s) =
   (\s. SND s <> k \/ rg_agrees ok old es s))
Proof
  rw[FUN_EQ_THM] >> Cases_on `SND s = k` >> simp[rg_agrees_def]
QED

Theorem rg_fresh_locality:
  ALOOKUP ds k = ALOOKUP es k ==>
  rg_fresh body ok resume k old fresh ds ss =
  rg_fresh body ok resume k old fresh es ss
Proof
  strip_tac >>
  `(\s. SND s <> k \/ rg_agrees ok old ds s) =
   (\s. SND s <> k \/ rg_agrees ok old es s)` by metis_tac[rge_selected_seams] >>
  pure_rewrite_tac[rg_fresh_def] >> asm_rewrite_tac[]
QED

(* The conclusion is the full native response, including its selected
   clock suffix, warrant, reply and callback result. Other newly supplied
   branches may themselves have incompatible seams. *)
Theorem rg_run_other_hole:
  rg_shape old fresh ds ss /\ MEM j (rg_missing fresh ds) /\ j <> k ==>
  rg_run 2 k old fresh ((j,branch)::ds) ss fs vs start pre post l r w a B =
  rg_run 2 k old fresh ds ss fs vs start pre post l r w a B
Proof
  strip_tac >>
  `rg_shape old fresh ((j,branch)::ds) ss` by metis_tac[rg_supply_hole] >>
  simp[rg_run_def] >> rw[] >> irule rg_fresh_locality >> simp[ALOOKUP_def]
QED

Triviality rge_partial_append:
  (!k. MEM k (MAP FST ds) ==> ~MEM k (MAP FST es)) ==>
  let plan = \rows. rg_run 0 q old fresh rows ss fs vs s pre post l r w a B in
  (rg_partial (plan (ds ++ es)) <=> rg_partial (plan ds) /\ rg_partial (plan es))
Proof
  strip_tac >>
  `!body ok. rg_partial (rg_plan body ok old fresh (ds ++ es) ss) <=>
    rg_partial (rg_plan body ok old fresh ds ss) /\
    rg_partial (rg_plan body ok old fresh es ss)`
    by (simp[rge_plan_status,EVERY_MEM] >> metis_tac[rge_agrees_append]) >>
  simp[LET_THM,rg_run_def,rge_shape_append] >>
  Cases_on `rg_keys fs vs l r B` >> simp[rg_partial_def] >>
  Cases_on `rg_shape old fresh ds ss` >> Cases_on `rg_shape old fresh es ss` >>
  simp[rg_partial_def] >> metis_tac[rg_partial_def]
QED

Triviality rge_partial_shards:
  !shards. ALL_DISTINCT (MAP FST (FLAT shards)) ==>
  let plan = \rows. rg_run 0 q old fresh rows ss fs vs s pre post l r w a B in
  (rg_partial (plan (FLAT shards)) <=>
   rg_partial (plan []) /\ EVERY (\rows. rg_partial (plan rows)) shards)
Proof
  Induct >> simp[LET_THM,ALL_DISTINCT_APPEND] >> rpt strip_tac >>
  drule rge_partial_append >> simp[LET_THM] >> metis_tac[]
QED

(* A finite collection of vats can independently report partial success.
   The empty plan validates the common declaration even with zero vats.
   Readiness needs no particular evaluation order on the disjoint shards. *)
Theorem rg_finite_vat_assembly:
  ALL_DISTINCT (MAP FST (FLAT shards)) ==>
  let plan = \rows. rg_run 0 q old fresh rows ss fs vs s pre post l r w a B in
  ((plan (FLAT shards) = [1]) <=>
   rg_partial (plan []) /\ EVERY (\rows. rg_partial (plan rows)) shards /\
   !k. MEM k fresh ==> ?rows. MEM rows shards /\ MEM k (MAP FST rows))
Proof
  strip_tac >>
  `!rows. (rg_run 0 q old fresh rows ss fs vs s pre post l r w a B = [1]) <=>
   rg_partial (rg_run 0 q old fresh rows ss fs vs s pre post l r w a B) /\
   !k. MEM k fresh ==> MEM k (MAP FST rows)`
    by (simp[rg_run_def,LET_THM] >> rw[] >>
        simp[rg_partial_def,rg_plan_ready,rg_plan_missing,rg_missing_empty] >>
        metis_tac[]) >>
  simp[LET_THM] >>
  drule rge_partial_shards >> simp[LET_THM,MAP_FLAT,MEM_FLAT,MEM_MAP] >>
  metis_tac[]
QED

(* The previous service might have succeeded before the family was total.
   Once the new cut accepts the family, only its two concrete port checks
   remain. The equality includes every original receipt field. *)
Theorem rg_ready_receipt_recheck:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh ds ss fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] /\
  rg_run 0 q old fresh ds ss gs vs s pre post l r w a B = [1] ==>
  ((rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
     [1;k;src;dst;c;w0;w1;a0;a1;v]) <=>
    rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1)
Proof
  strip_tac >>
  `?word body. ALOOKUP (if mode = 1 then old else ds) i = SOME (word,body) /\
    rq_move fs vs s pre (post ++ word) l r w a body B =
      [1;k;src;dst;c;w0;w1;a0;a1;v]` by metis_tac[rg_selected_receipt] >>
  `rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
   rg_resume gs vs s pre post l r w a B (word,body)` by
    (Cases_on `mode = 1` >> gvs[] >> metis_tac[rg_ready_branches]) >>
  `MEM (i,word,body) (old ++ ds)` by
    (Cases_on `mode = 1` >> fs[] >> metis_tac[ALOOKUP_MEM,MEM_APPEND]) >>
  fs[rg_ready_exact,rg_keys_def,rg_resume_def,rq_move_success,EVERY_MEM] >>
  qpat_x_assum `!b. MEM b old ==> _` (qspec_then `(i,word,body)` mp_tac) >>
  qpat_x_assum `!b. MEM b ds ==> _` (qspec_then `(i,word,body)` mp_tac) >>
  simp[rg_body_ok_def] >> metis_tac[]
QED

Triviality rgr_nat_key_recheck:
  cv_decide fs (MAP (K RNat) vs) t RNat ==>
  (cv_decide gs (MAP (K RNat) vs) t RNat <=> rc_supported (rc_admits gs) t)
Proof
  strip_tac >> drule cv_cut_recheck >> disch_then (qspec_then `gs` mp_tac) >>
  simp[cv_supported_type_def,EVERY_MAP]
QED

Theorem rg_keys_recheck:
  rg_keys fs vs l r B ==>
  (rg_keys gs vs l r B <=>
   rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
   cv_supported_type (rc_admits gs) B)
Proof
  simp[rg_keys_def] >> metis_tac[rgr_nat_key_recheck,cv_type_recheck]
QED

Triviality rgr_seam_retag:
  rg_agrees (rg_seam_ok fs vs l B) old ds s /\
  EVERY (\b. rg_body_ok gs vs l B (SND (SND b))) (old ++ ds) ==>
  rg_agrees (rg_seam_ok gs vs l B) old ds s
Proof
  simp[rg_agrees_def,EVERY_MEM] >>
  Cases_on `ALOOKUP ds (SND s)` >> simp[] >>
  Cases_on `ALOOKUP old (FST s)` >> simp[rg_seam_ok_def] >>
  metis_tac[ALOOKUP_MEM,SND]
QED

(* Captures precisely the ground facts an already admitted family reads at
   a new cut. Route words, conversion and equality of open callbacks are
   independent of the fact table and impose no additional ground demands. *)
Definition rg_family_demands_def:
  rg_family_demands gs l r B rows <=>
    rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
    cv_supported_type (rc_admits gs) B /\
    EVERY (\b. rc_supported (rc_admits gs) (SND (SND b))) rows
End

Triviality rgr_rows_retag:
  EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) rows /\
  rc_supported (rc_admits gs) l /\ cv_supported_type (rc_admits gs) B ==>
  (EVERY (\b. rg_body_ok gs vs l B (SND (SND b))) rows <=>
   EVERY (\b. rc_supported (rc_admits gs) (SND (SND b))) rows)
Proof
  simp[EVERY_MEM] >> metis_tac[rg_body_recheck]
QED

Triviality rgr_all_seams:
  EVERY (rg_agrees (rg_seam_ok fs vs l B) old ds) ss /\
  EVERY (\b. rg_body_ok gs vs l B (SND (SND b))) (old ++ ds) ==>
  EVERY (rg_agrees (rg_seam_ok gs vs l B) old ds) ss
Proof
  Induct_on `ss` >> simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] rgr_seam_retag]
QED

Triviality rgr_family_retag:
  rg_keys fs vs l r B /\
  EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) (old ++ ds) /\
  EVERY (rg_agrees (rg_seam_ok fs vs l B) old ds) ss ==>
  (rg_keys gs vs l r B /\
   EVERY (\b. rg_body_ok gs vs l B (SND (SND b))) (old ++ ds) /\
   EVERY (rg_agrees (rg_seam_ok gs vs l B) old ds) ss <=>
   rg_family_demands gs l r B (old ++ ds))
Proof
  pure_rewrite_tac[rg_family_demands_def] >> strip_tac >>
  `rg_keys gs vs l r B <=> rc_supported (rc_admits gs) l /\
   rc_supported (rc_admits gs) r /\ cv_supported_type (rc_admits gs) B`
    by metis_tac[rg_keys_recheck] >>
  Cases_on `rg_keys gs vs l r B` >>
  metis_tac[rgr_rows_retag,rgr_all_seams]
QED

Triviality rgr_holes_exact:
  (rg_run 0 i old fresh ds ss fs vs start pre post l r w a B = 3::hs) <=>
  rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\
  EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) (old ++ ds) /\
  EVERY (rg_agrees (rg_seam_ok fs vs l B) old ds) ss /\
  hs = rg_missing fresh ds /\ hs <> []
Proof
  Cases_on `rg_shape old fresh ds ss` >> Cases_on `rg_keys fs vs l r B` >>
  simp[rg_run_def,LET_THM,rg_plan_missing]
QED

(* A carried plan may still be waiting for donors. Its exact ordered list
   of holes, or its ready status, survives under the same criterion. *)
Theorem rg_plan_cut_recheck:
  rg_partial report /\
  rg_run 0 i old fresh ds ss fs vs start pre post l r w a B = report ==>
  ((rg_run 0 i old fresh ds ss gs vs start pre post l r w a B = report) <=>
   rg_family_demands gs l r B (old ++ ds))
Proof
  rewrite_tac[rg_partial_def] >>
  pure_rewrite_tac[GSYM AND_IMP_INTRO] >>
  disch_then (DISJ_CASES_THEN2 SUBST1_TAC (CHOOSE_THEN SUBST1_TAC)) >>
  pure_rewrite_tac[rg_ready_exact,rgr_holes_exact] >>
  metis_tac[rgr_family_retag]
QED

Triviality rge_move_result:
  rq_move fs vs s pre post l r w a body B = success /\ success <> [0] ==>
  rq_move gs vs s pre post l r w a body B = success \/
  rq_move gs vs s pre post l r w a body B = [0]
Proof simp[rq_move_def,LET_THM] >> rw[]
QED

(* Regrafting a formerly live family and replaying a selection have two
   observable checks. The plan validates the syntax's ground demands;
   revoking either concrete ticket then produces the native refusal [0]. *)
Theorem rg_regraft_receipt:
  (mode = 1 \/ mode = 2) /\
  rg_run 0 q old fresh ds ss fs vs s pre post l r w a B = [1] /\
  rg_run mode i old fresh ds ss fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] /\
  rg_family_demands gs l r B (old ++ ds) ==>
  rg_run 0 q old fresh ds ss gs vs s pre post l r w a B = [1] /\
  rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
   if rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1 then
      [1;k;src;dst;c;w0;w1;a0;a1;v] else [0]
Proof
  strip_tac >>
  `rg_run 0 q old fresh ds ss gs vs s pre post l r w a B = [1]`
    by metis_tac[rg_plan_cut_recheck,rg_partial_def] >>
  simp[] >>
  `?word body. ALOOKUP (if mode = 1 then old else ds) i = SOME (word,body) /\
    rq_move fs vs s pre (post ++ word) l r w a body B =
      [1;k;src;dst;c;w0;w1;a0;a1;v]` by metis_tac[rg_selected_receipt] >>
  `rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
   rg_resume gs vs s pre post l r w a B (word,body)` by
    (Cases_on `mode = 1` >> gvs[] >> metis_tac[rg_ready_branches]) >>
  `rq_move gs vs s pre (post ++ word) l r w a body B = [1;k;src;dst;c;w0;w1;a0;a1;v] \/
   rq_move gs vs s pre (post ++ word) l r w a body B = [0]` by
    (`[1;k;src;dst;c;w0;w1;a0;a1;v] <> [0n]` by simp[] >> metis_tac[rge_move_result]) >>
  `(rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
     [1;k;src;dst;c;w0;w1;a0;a1;v]) <=>
    rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1`
    by (irule rg_ready_receipt_recheck >> metis_tac[]) >>
  `rg_resume gs vs s pre post l r w a B (word,body) =
   rq_move gs vs s pre (post ++ word) l r w a body B` by simp[rg_resume_def] >>
  Cases_on `rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1` >>
  simp[] >> metis_tac[]
QED
