Theory dependentFrameRunLaws
Ancestors
  dependentFrame dependentFrameKey dependentFrameDemand dependentFrameWarrant
  dependentFrameBranch dependentFrameBranchStability dependentFrameStatus
  requestGrowth requestGrowthSeam requestGrowthReceipt
  requestTicketMove requestTransport residentConvertedTyping residentCalculus
  residentChecker presentationAdmission list pair pred_set

Theorem df_prepare_ready_parts:
  ph <> 0 /\
  df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B = [1] ==>
  let ground = df_request_facts l r B (df_rows mode i old fresh ds ss) in
    df_cut k (TAKE k tape) vs l r /\ df_suffix k vs l r /\
    df_shape (MAP (K RNat) vs) l RNat /\ df_shape (MAP (K RNat) vs) r RNat /\
    cv_wft (rc_admits ground) (rq_context l vs) B /\
    df_select mode i old fresh ds ss ground vs l B = [1]
Proof
  rw[df_prepare_def,LET_THM] >> gvs[df_tape_ok_def]
QED

Theorem df_return_support:
  ph <> 0 /\ ph <> 2 /\ df_lookup mode i old ds = SOME row ==>
  (df_missing fs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) = [] <=>
   df_missing fs (df_request_facts l r B (df_rows mode i old fresh ds ss)) = [] /\
   df_warrants fs vs start pre post l w row /\ df_replies fs vs start pre post l a row)
Proof
  simp[df_required_def,df_missing_empty,df_warrants_def,df_replies_def,
       LET_THM,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Triviality df_nat_judgment_facts:
  df_judgment_facts (MAP (K RNat) vs) l RNat = df_term_facts l
Proof
  `pa_ctxfacts (MAP (K RNat) vs) = []` by (Induct_on `vs` >> simp[]) >>
  simp[df_judgment_facts_def,pa_manifest_def,df_term_facts_def]
QED

Theorem df_live_keys:
  let ground = df_request_facts l r B rows in
  df_shape (MAP (K RNat) vs) l RNat /\ df_shape (MAP (K RNat) vs) r RNat /\
  df_cut k witness vs l r /\ df_suffix k vs l r /\
  cv_wft (rc_admits ground) (rq_context l vs) B /\ df_missing fs ground = [] ==>
  rg_keys fs vs l r B
Proof
  simp[LET_THM] >> strip_tac >>
  `df_missing fs (df_term_facts l) = [] /\ df_missing fs (df_term_facts r) = [] /\
   df_missing fs (df_type_facts B) = []` by
    (fs[df_missing_empty,df_request_facts_def,SUBSET_DEF] >> metis_tac[]) >>
  `cv_wft (rc_admits fs) (rq_context l vs) B` by metis_tac[df_request_wft] >>
  fs[rg_keys_def,df_decide_exact,df_nat_judgment_facts] >> metis_tac[df_cut_suffix_iff]
QED

Theorem df_return_materializes:
  ph <> 0 /\ ph <> 2 /\ mode <> 0 /\
  df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
  df_missing fs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) = [] /\
  df_lookup mode i old ds = SOME row ==>
  rg_run mode i old fresh ds ss fs vs start pre post l r w a B =
    df_value vs start pre post l w a row
Proof
  strip_tac >>
  drule_all df_prepare_ready_parts >> simp[LET_THM] >> strip_tac >>
  drule_all df_return_support >> simp[] >> strip_tac >>
  `rg_keys fs vs l r B` by metis_tac[SIMP_RULE (srw_ss()) [LET_THM] df_live_keys] >>
  `df_select mode i old fresh ds ss fs vs l B = [1]` by metis_tac[df_select_materialize] >>
  drule_all df_selected_resume >> strip_tac >> gvs[] >>
  fs[rg_keys_def,rg_body_ok_def] >> metis_tac[df_move_ready]
QED

(* One-step completion and post-dispatch completion both reconstruct the
   same direct resident computation at the receiver's current fact table. *)
Theorem df_run_selected_receipt:
  (ph = 1 \/ ph = 3) /\ (mode = 1 \/ mode = 2) /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  rg_run mode i old fresh ds ss fs vs start pre post l r w a B =
    [1;key;src;dst;c;w0;w1;a0;a1;v]
Proof
  rpt strip_tac >> gvs[df_run_receipt_iff] >> metis_tac[df_return_materializes,DECIDE ``1n <> 0 /\ 1n <> 2 /\ 3n <> 0 /\ 3n <> 2 /\ 2n <> 0``]
QED

Theorem df_run_selected_typed:
  (ph = 1 \/ ph = 3) /\ (mode = 1 \/ mode = 2) /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
  MEM (src,key,w0) fs /\ MEM (2+src,key,a0) fs /\
  MEM (dst,key,w1) fs /\ MEM (2+dst,key,a1) fs
Proof metis_tac[df_run_selected_receipt,rg_selected_typed_receipt]
QED

Theorem df_run_selected_ground:
  (ph = 1 \/ ph = 3) /\ (mode = 1 \/ mode = 2) /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a (RGround root stmt) =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  let env = rq_env (a0::w0::c::src::vs) in
  MEM (rc_eval env root,rc_eval env stmt,v) fs
Proof
  simp[LET_THM] >> metis_tac[df_run_selected_typed,rc_sem_type_def,rc_admits_def]
QED
