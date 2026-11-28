Theory dependentFramePredecessor
Ancestors
  dependentFrame dependentFrameCapture dependentFrameHandoff dependentFrameRunLaws
  dependentFrameDemand dependentFrameBranch dependentFrameKey dependentFrameStatus
  dependentFrameWarrant residentCalculus residentConvertedTyping requestGrowthCover
  list pair pred_set arithmetic

Triviality df_strip_offer:
  df_prepare 3 n tape mode i old fresh ds ss vs start pre post l r w B = [1] ==>
  df_prepare 2 n (TAKE n tape) mode i old fresh ds ss vs start pre post l r w B = [1] /\
  df_cut n (TAKE n tape) vs l r /\
  ?row. df_lookup mode i old ds = SOME row /\ DROP n tape = df_offer vs start pre post l w row
Proof
  strip_tac >>
  `df_tape_ok 3 n tape mode i old ds vs start pre post l r w` by
    (qpat_x_assum `df_prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[df_prepare_def,LET_THM] >> rw[] >> gvs[]) >>
  `df_cut n (TAKE n tape) vs l r` by fs[df_tape_ok_def] >>
  `LENGTH (TAKE n tape) = n` by metis_tac[df_cut_def,df_prefix_length] >>
  `df_tape_ok 2 n (TAKE n tape) mode i old ds vs start pre post l r w` by
    simp[df_tape_ok_def,TAKE_TAKE_MIN] >>
  Cases_on `df_lookup mode i old ds` >> fs[df_tape_ok_def] >>
  fs[df_prepare_def,LET_THM,df_tape_ok_def,TAKE_TAKE_MIN] >> rw[] >> fs[]
QED

Triviality df_return_subsumes_issue:
  df_missing fs (df_required 3 mode i old fresh ds ss vs start pre post l r w a B) = [] ==>
  df_missing fs (df_required 2 mode i old fresh ds ss vs start pre post l r w other B) = [] /\
  df_missing fs (df_term_facts l ++ df_term_facts r) = []
Proof
  Cases_on `df_lookup mode i old ds` >>
  simp[df_missing_empty,df_required_def,df_request_facts_def,LET_THM] >> metis_tac[]
QED

(* Invert an accepted return with an arbitrary input tape. The receiver can
   reconstruct both predecessor transitions at its own cut. A capture can
   have occurred before the fresh declarations existed. This proves the
   existence of a valid derivation; a vat journal records its actual origin. *)
Theorem df_return_predecessors:
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  (df_run 2 n (TAKE n tape) mode i old fresh ds ss fs vs start pre post l r w 0 B =
     7::DROP n tape) /\
  (!fresh0 ds0 ss0. rg_shape old fresh0 ds0 ss0 ==>
    df_run 0 n [] mode i old fresh0 ds0 ss0 fs vs start pre post l r w 0 B =
      5::TAKE n tape) /\
  DROP n tape = [k;src;dst;c;w0;w1]
Proof
  strip_tac >>
  `mode = 1 \/ mode = 2` by
    (Cases_on `mode = 0` >> Cases_on `2 < mode` >>
     fs[df_run_def,df_prepare_def,df_pending_def,LET_THM] >> decide_tac) >>
  `df_prepare 3 n tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
   df_missing fs (df_required 3 mode i old fresh ds ss vs start pre post l r w a B) = []`
    by metis_tac[df_run_receipt_iff] >>
  imp_res_tac df_strip_offer >> imp_res_tac df_return_subsumes_issue >>
  `df_shape (MAP (K RNat) vs) l RNat /\ df_shape (MAP (K RNat) vs) r RNat`
    by metis_tac[SIMP_RULE (srw_ss()) [LET_THM] (Q.INST [`ph` |-> `3`] df_prepare_ready_parts)] >>
  `DROP n tape = [k;src;dst;c;w0;w1]` by metis_tac[df_return_offer] >>
  simp[df_issue_iff,df_capture_exact,df_decide_exact,df_key_manifest] >>
  fs[df_missing_empty] >> metis_tac[DECIDE ``1n <= 2 /\ 2n <= 2 /\ 1n <> 0 /\ 2n <> 0``]
QED
