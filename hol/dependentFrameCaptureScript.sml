Theory dependentFrameCapture
Ancestors
  dependentFrame dependentFrameStatus dependentFrameDemand dependentFrameKey
  dependentFrameWarrant presentationAdmission residentConvertedTyping residentCalculus
  requestGrowthCover list pair pred_set arithmetic

Theorem df_key_manifest:
  df_judgment_facts (MAP (K RNat) vs) term RNat = df_term_facts term
Proof
  `pa_ctxfacts (MAP (K RNat) vs) = []` by (Induct_on `vs` >> simp[]) >>
  simp[df_judgment_facts_def,pa_manifest_def,df_term_facts_def]
QED

Triviality df_capture_shape:
  (df_prepare 0 k tape mode i old fresh ds ss vs start pre post l r w B = [1]) <=>
    mode <= 2 /\ tape = [] /\ rg_shape old fresh ds ss /\
    df_shape (MAP (K RNat) vs) l RNat /\ df_shape (MAP (K RNat) vs) r RNat /\
    df_cut k (df_prefix k l) vs l r
Proof
  simp[df_prepare_def,df_tape_ok_def,df_cut_def,LET_THM] >>
  rw[] >> gvs[NOT_LESS] >> decide_tac
QED

Triviality df_capture_result:
  (df_run 0 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 5::prefix) <=>
    df_prepare 0 k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
    df_missing fs (df_term_facts l ++ df_term_facts r) = [] /\ prefix = df_prefix k l
Proof
  mp_tac (Q.INST [`ph` |-> `0`] (SIMP_RULE (srw_ss()) [LET_THM] df_prepare_tags)) >>
  simp[df_run_def,LET_THM,df_required_def] >> strip_tac >>
  simp[df_pending_def,df_emit_def,df_facts_report_def,NULL_EQ] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem df_capture_exact:
  (df_run 0 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 5::prefix) <=>
    mode <= 2 /\ tape = [] /\ rg_shape old fresh ds ss /\
    cv_decide fs (MAP (K RNat) vs) l RNat /\ cv_decide fs (MAP (K RNat) vs) r RNat /\
    df_cut k prefix vs l r
Proof
  simp[df_capture_result,df_capture_shape,df_decide_exact,df_key_manifest,
       df_missing_empty,df_cut_def] >> metis_tac[]
QED

(* Both observed prefixes are checked before any suffix, branch requirement
   or ticket is consulted. In particular the first unfrozen coordinate may
   expose an obstruction even after a successful capture. *)
Theorem df_reopen_bad_suffix:
  mode <= 2 /\ ~df_suffix k vs l r ==>
  df_run 1 k tape mode i old fresh ds ss fs vs start pre post l r w a B = [0]
Proof
  simp[df_run_def,df_prepare_def,df_pending_def,LET_THM] >> rw[] >> simp[]
QED

Theorem df_reopen_bad_prefix:
  mode <= 2 /\ ~(df_cut k tape vs l r) ==>
  df_run 1 k tape mode i old fresh ds ss fs vs start pre post l r w a B = [0]
Proof
  Cases_on `LENGTH tape = k` >>
  simp[df_run_def,df_prepare_def,df_tape_ok_def,df_pending_def,LET_THM] >> rw[] >> fs[]
QED
