Theory dependentFrameStatus
Ancestors
  dependentFrame dependentFrameBranch dependentFrameDemand dependentFrameWarrant
  requestGrowth list pair option

Triviality df_select_tags:
  let s = df_select mode i old fresh ds ss fs vs l B in
    s = [0] \/ s = [1] \/ s = [2] \/ (?holes. s = 3::holes) \/
    ?j j'. s = [4;j;j']
Proof
  simp[df_select_def,rg_plan_def,rg_fresh_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem df_prepare_tags:
  let s = df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B in
    s = [0] \/ s = [1] \/ s = [2] \/ (?holes. s = 3::holes) \/
    ?j j'. s = [4;j;j']
Proof
  simp[df_prepare_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] df_select_tags]
QED

(* Preparation's singleton success cannot be read as a completed receipt.
   A completed receipt has an actual key and is produced by the selected row. *)
Theorem df_run_receipt_iff:
  (ph = 1 \/ ph = 3) /\ (mode = 1 \/ mode = 2) ==>
  (df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B =
      1::key::rest <=>
   df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
   df_missing fs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) = [] /\
   ?row. df_lookup mode i old ds = SOME row /\
         df_value vs start pre post l w a row = 1::key::rest)
Proof
  strip_tac >>
  `ph <> 0 /\ ph <> 2 /\ mode <> 0` by decide_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM] df_prepare_tags) >>
  simp[df_run_def,LET_THM] >> strip_tac >>
  simp[df_pending_def,df_facts_report_def,df_emit_def,NULL_EQ] >>
  BasicProvers.every_case_tac >> gvs[]
QED
