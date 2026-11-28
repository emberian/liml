Theory dependentFrameRepair
Ancestors
  dependentFrame dependentFrameStatus dependentFrameDemand
  dependentFrameKey dependentFrameWarrant arithmetic list pair pred_set

(* These are the outcomes a receiver may resume or carry further. A list of
   missing donor names is admissible as a partial state of the reply fiber. *)
Definition df_live_result_def:
  df_live_result (out:num list) <=> case out of
    [] => F | tag::words => tag = 1 \/ tag = 3 \/ tag = 5 \/ tag = 7
End

Theorem df_facts_not_live[simp]:
  ~df_live_result (df_facts_report needs)
Proof simp[df_live_result_def,df_facts_report_def]
QED

Triviality df_flat_triples:
  !xs ys:(num # num # num) list.
    FLAT (MAP (\(r,k,p). [r;k;p]) xs) = FLAT (MAP (\(r,k,p). [r;k;p]) ys) <=> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[] >>
  TRY (PairCases_on `h` >> simp[]) >> TRY (PairCases_on `h'` >> simp[]) >> metis_tac[]
QED

Theorem df_report_injective:
  df_facts_report xs = df_facts_report ys <=> xs = ys
Proof simp[df_facts_report_def,df_flat_triples] >> metis_tac[]
QED

Theorem df_run_recheck:
  df_live_result out /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = out ==>
  let needs = df_missing gs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) in
  df_run ph k tape mode i old fresh ds ss gs vs start pre post l r w a B =
    if NULL needs then out else df_facts_report needs
Proof
  simp_tac bool_ss [df_run_def,LET_THM] >>
  qabbrev_tac `status = df_prepare ph k tape mode i old fresh ds ss vs start pre post l r w B` >>
  `status = [0] \/ status = [1] \/ status = [2] \/ (?hs. status = 3::hs) \/ ?j v. status = [4;j;v]`
    by (qunabbrev_tac `status` >> ACCEPT_TAC (SIMP_RULE bool_ss [LET_THM] df_prepare_tags)) >>
  strip_tac >> gvs[df_pending_def,df_live_result_def] >>
  BasicProvers.every_case_tac >> gvs[df_live_result_def,df_facts_report_def]
QED

(* No amount of fact donation fixes a malformed prefix or an intrinsic seam
   conflict. For a live archival result the residual is necessary and sufficient. *)
Theorem df_run_recheck_iff:
  df_live_result out /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = out ==>
  (df_run ph k tape mode i old fresh ds ss gs vs start pre post l r w a B = out <=>
   df_missing gs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) = [])
Proof
  strip_tac >>
  mp_tac df_run_recheck >>
  asm_rewrite_tac[LET_THM,NULL_EQ] >>
  Cases_on `df_missing gs (df_required ph mode i old fresh ds ss vs start pre post l r w a B) = []` >>
  simp[] >> rw[] >> gvs[] >> strip_tac >> gvs[] >>
  qpat_x_assum `df_facts_report _ = _` (fn th => fs[GSYM th])
QED

Theorem df_run_donation_exact:
  df_live_result out /\
  df_run ph k tape mode i old fresh ds ss fs vs start pre post l r w a B = out ==>
  (df_run ph k tape mode i old fresh ds ss (batch ++ gs) vs start pre post l r w a B = out <=>
   set (df_missing gs (df_required ph mode i old fresh ds ss vs start pre post l r w a B)) SUBSET set batch)
Proof metis_tac[df_run_recheck_iff,df_missing_least]
QED
