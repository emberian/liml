Theory dependentFrameReissue
Ancestors
  dependentFrame dependentFrameDemand dependentFrameHandoff
  dependentFramePredecessor dependentFrameRepair list pred_set

(* A receiver that admits the return can reconstruct the offer from the
   key prefix and retained programs, before learning any placeholder reply. *)
Theorem df_return_reissues:
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w reply B =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  df_run 2 n (TAKE n tape) mode i old fresh ds ss fs vs start pre post l r w placeholder B =
    7::DROP n tape
Proof metis_tac[df_return_predecessors,df_issue_no_reply]
QED

(* At another cut, the evidence needed for reconstruction consists of the
   key literals and endpoint warrants. It may omit the return's reply facts. *)
Theorem df_return_reissue_at_cut:
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w reply B =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  let missing = df_missing gs (df_required 2 mode i old fresh ds ss vs start pre post l r w placeholder B) in
    df_run 2 n (TAKE n tape) mode i old fresh ds ss gs vs start pre post l r w placeholder B =
      if NULL missing then 7::DROP n tape else df_facts_report missing
Proof
  strip_tac >>
  drule df_return_reissues >>
  disch_then (qspec_then `placeholder` assume_tac) >>
  irule df_run_recheck >> simp[df_live_result_def] >> metis_tac[]
QED

Theorem df_return_reissue_donation:
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w reply B =
    [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  (df_run 2 n (TAKE n tape) mode i old fresh ds ss (batch ++ gs) vs start pre post l r w placeholder B =
    7::DROP n tape <=>
   set (df_missing gs (df_required 2 mode i old fresh ds ss vs start pre post l r w placeholder B))
     SUBSET set batch)
Proof
  strip_tac >> irule df_run_donation_exact >> simp[df_live_result_def] >>
  metis_tac[df_return_reissues]
QED
