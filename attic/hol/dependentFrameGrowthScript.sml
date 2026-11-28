Theory dependentFrameGrowth
Ancestors
  dependentFrame dependentFrameBranch dependentFrameStatus dependentFrameRunLaws
  dependentFrameBranchStability dependentFrameCapture dependentFrameKey
  dependentFrameDemand dependentFrameWarrant requestGrowth requestGrowthLaws
  requestGrowthExtension requestGrowthQuotient requestGrowthCover requestGrowthSeam
  requestTransport residentCalculus residentChecker residentConvertedTyping
  list alist pair option arithmetic

(* The key-prefix witness is independent even of which well-shaped family
   was present at capture. These are returned receipts from df_run. The
   full portable frames still contain their respective branch programs. *)
Theorem df_capture_across_growth:
  m <= 2 /\ m' <= 2 /\ rg_shape old fresh ds ss /\ rg_shape old' fresh' ds' ss' ==>
  df_run 0 k tape m i old fresh ds ss fs vs start pre post l r w a B =
  df_run 0 k tape m' j old' fresh' ds' ss' fs vs start pre post l r w a B
Proof
  strip_tac >>
  simp[df_run_def,df_prepare_def,df_required_def,df_emit_def,df_tape_ok_def,LET_THM]
QED

(* Reopening an old branch can even preserve a refusal. Comparison of
   complete status lists also covers outstanding fact demands and offers. *)
Theorem df_old_after_growth:
  rg_shape old fresh ds ss /\ rg_shape old fresh' ds' ss' ==>
  df_run ph k tape 1 i old fresh ds ss fs vs start pre post l r w a B =
  df_run ph k tape 1 i old fresh' ds' ss' fs vs start pre post l r w a B
Proof
  strip_tac >>
  simp[df_run_def,df_prepare_def,df_required_def,df_emit_def,df_tape_ok_def,
       df_rows_def,df_select_def,df_lookup_def,LET_THM]
QED

Triviality dfg_first_bad_filter:
  !ss. rg_first_bad (\s. SND s <> i \/ ok s) ss =
       rg_first_bad ok (FILTER (\s. SND s = i) ss)
Proof
  Induct >- simp[rg_first_bad_def] >> qx_gen_tac `h` >> Cases_on `SND h = i` >>
  Cases_on `ok h` >> simp[rg_first_bad_def]
QED

Triviality dfg_incident_rim:
  FILTER (\s. SND s = i) ss = FILTER (\s. SND s = i) ss' ==>
  rg_incident old ss i = rg_incident old ss' i
Proof
  strip_tac >>
  `!k. MEM (k,i) ss <=> MEM (k,i) ss'` by
    (gen_tac >> qpat_x_assum `FILTER _ _ = _` (mp_tac o AP_TERM ``MEM (k,i)``) >>
     simp[MEM_FILTER]) >>
  simp[rg_incident_def]
QED

Triviality dfg_fresh_rim:
  (MEM i fresh <=> MEM i fresh') /\ ALOOKUP ds i = ALOOKUP ds' i /\
  FILTER (\s. SND s = i) ss = FILTER (\s. SND s = i) ss' ==>
  rg_fresh body ok resume i old fresh ds ss =
  rg_fresh body ok resume i old fresh' ds' ss'
Proof
  strip_tac >>
  irule EQ_TRANS >>
  qexists_tac `rg_fresh body ok resume i old fresh ds' ss` >>
  conj_tac >- metis_tac[rg_fresh_locality] >>
  simp[rg_fresh_def,dfg_first_bad_filter]
QED

(* The selected donor, declaration and ordered incident seams completely
   determine the fresh-side result at a fixed lexical cut. Other callbacks
   may be ill typed, and other seams may already conflict. *)
Theorem df_fresh_after_growth:
  rg_shape old fresh ds ss /\ rg_shape old fresh' ds' ss' /\
  (MEM i fresh <=> MEM i fresh') /\ ALOOKUP ds i = ALOOKUP ds' i /\
  FILTER (\s. SND s = i) ss = FILTER (\s. SND s = i) ss' ==>
  df_run ph k tape 2 i old fresh ds ss fs vs start pre post l r w a B =
  df_run ph k tape 2 i old fresh' ds' ss' fs vs start pre post l r w a B
Proof
  strip_tac >>
  `rg_incident old ss i = rg_incident old ss' i` by metis_tac[dfg_incident_rim] >>
  `df_rows 2 i old fresh ds ss = df_rows 2 i old fresh' ds' ss'`
    by simp[df_rows_def,df_lookup_def] >>
  `!ground. df_select 2 i old fresh ds ss ground vs l B =
            df_select 2 i old fresh' ds' ss' ground vs l B`
    by (simp[df_select_def,LET_THM] >> metis_tac[dfg_fresh_rim]) >>
  simp[df_run_def,df_prepare_def,df_required_def,df_emit_def,df_tape_ok_def,
       df_lookup_def,LET_THM]
QED

Theorem df_fresh_append_unrelated:
  rg_shape old fresh ds ss /\ rg_shape old (fresh ++ more) (ds ++ supply) (ss ++ rim) /\
  ~MEM i more /\ ALOOKUP supply i = NONE /\ EVERY (\s. SND s <> i) rim ==>
  df_run ph k tape 2 i old (fresh ++ more) (ds ++ supply) (ss ++ rim)
    fs vs start pre post l r w a B =
  df_run ph k tape 2 i old fresh ds ss fs vs start pre post l r w a B
Proof
  strip_tac >> irule df_fresh_after_growth >> simp[FILTER_APPEND_DISTRIB,ALOOKUP_APPEND] >>
  Cases_on `ALOOKUP ds i` >> simp[FILTER_EQ_NIL]
QED

Triviality dfg_reopen_select:
  df_cut k tape vs l r /\ rg_keys fs vs l r B /\ rg_shape old fresh ds ss ==>
  df_prepare 1 k tape 2 i old fresh ds ss vs s pre post l r w B =
    df_select 2 i old fresh ds ss
      (df_request_facts l r B (df_rows 2 i old fresh ds ss)) vs l B
Proof
  strip_tac >>
  `0 < k /\ k <= SUC (LENGTH vs) /\ LENGTH tape = k`
    by fs[df_cut_def,df_prefix_length] >>
  `df_suffix k vs l r` by metis_tac[df_cut_def,rg_keys_def,df_cut_suffix_iff] >>
  `df_shape (MAP (K RNat) vs) l RNat /\ df_shape (MAP (K RNat) vs) r RNat`
    by metis_tac[rg_keys_def,df_decide_exact] >>
  `cv_wft (rc_admits (df_request_facts l r B (df_rows 2 i old fresh ds ss)))
          (rq_context l vs) B` by metis_tac[df_request_wft,rg_keys_def] >>
  `TAKE k tape = tape` by metis_tac[TAKE_LENGTH_ID] >>
  simp[df_prepare_def,df_tape_ok_def,LET_THM]
QED

(* Adding a fresh name introduces a request for that name alone. The same
   checked normalization tape is replayed at the receiver's current cut. *)
Triviality dfg_declare_at_cut:
  df_cut k tape vs l r /\ rg_keys fs vs l r B /\
  rg_shape old fresh ds ss /\ rg_shape old (fresh ++ added) ds (ss ++ rim) /\
  ~MEM i fresh /\ MEM i added /\ ALOOKUP ds i = NONE ==>
  df_run 1 k tape 2 i old fresh ds ss fs vs s pre post l r w a B = [0] /\
  df_run 1 k tape 2 i old (fresh ++ added) ds (ss ++ rim)
    fs vs s pre post l r w a B = [3;i]
Proof
  strip_tac >>
  `df_missing fs (df_request_facts l r B []) = []`
    by (simp[df_request_support] >> metis_tac[rg_keys_recheck]) >>
  imp_res_tac dfg_reopen_select >>
  simp[df_run_def,LET_THM,dfg_reopen_select,df_select_def,rg_fresh_def,
       df_lookup_def,df_rows_def,df_required_def,df_pending_def]
QED

(* The receiver reuses the actual tape returned at capture. It may hold a
   different fact cut by the time the owner declares the new name. *)
Theorem df_declare_fresh_hole:
  df_run 0 k [] m j old fresh ds ss captured vs s pre post l r w a B = 5::tape /\
  rg_keys fs vs l r B /\ rg_shape old (fresh ++ added) ds (ss ++ rim) /\
  ~MEM i fresh /\ MEM i added /\ ALOOKUP ds i = NONE ==>
  df_run 1 k tape 2 i old fresh ds ss fs vs s pre post l r w a B = [0] /\
  df_run 1 k tape 2 i old (fresh ++ added) ds (ss ++ rim)
    fs vs s pre post l r w a B = [3;i]
Proof
  simp[df_capture_exact] >> metis_tac[dfg_declare_at_cut]
QED

Triviality dfg_diagnosis_ready:
  ((case bad of NONE => [1n] | SOME (i,j) => [4;i;j]) = [1] <=> bad = NONE)
Proof Cases_on `bad` >> simp[] >> PairCases_on `x` >> simp[]
QED

Triviality dfg_installed_select:
  rg_shape old fresh ds ss /\ MEM i fresh /\ ALOOKUP ds i = SOME row ==>
  (df_select 2 i old fresh ds ss fs vs l B = [1] <=>
   rg_body_ok fs vs l B (SND row) /\
   EVERY (\v. rg_seam_ok fs vs l B v row) (rg_incident old ss i))
Proof
  strip_tac >>
  `(EVERY (\s. SND s <> i \/ rg_agrees (rg_seam_ok fs vs l B) old ds s) ss <=>
    EVERY (\v. rg_seam_ok fs vs l B v row) (rg_incident old ss i))`
    by metis_tac[rg_selected_incidence] >>
  Cases_on `rg_body_ok fs vs l B (SND row)` >>
  fs[df_select_def,rg_fresh_def,LET_THM,dfg_diagnosis_ready,rg_first_bad_none]
QED

Triviality dfg_selected_support:
  rg_keys fs vs l r B /\ MEM i fresh /\ ALOOKUP ds i = SOME row /\
  rg_body_ok fs vs l B (SND row) /\
  EVERY (\v. rg_seam_ok fs vs l B v row) (rg_incident old ss i) ==>
  df_missing fs (df_request_facts l r B (df_rows 2 i old fresh ds ss)) = []
Proof
  simp[df_rows_def,df_lookup_def,df_request_support,EVERY_MEM] >> strip_tac >>
  simp[] >> fs[rg_seam_ok_def] >> metis_tac[rg_keys_recheck,rg_body_recheck]
QED

(* Installing a row in the new fiber materializes this exact receipt iff
   the donor, each incident old continuation and the endpoint evidence
   agree at the receiver. Other fresh branches can still be suspended. *)
Theorem df_installed_fresh_receipt:
  df_cut k tape vs l r /\ rg_keys fs vs l r B /\ rg_shape old fresh ds ss /\
  MEM i fresh /\ ALOOKUP ds i = SOME row ==>
  (df_run 1 k tape 2 i old fresh ds ss fs vs s pre post l r w a B =
   df_value vs s pre post l w a row <=>
   rg_body_ok fs vs l B (SND row) /\
   EVERY (\v. rg_seam_ok fs vs l B v row) (rg_incident old ss i) /\
   df_warrants fs vs s pre post l w row /\ df_replies fs vs s pre post l a row)
Proof
  strip_tac >>
  `?key rest. df_value vs s pre post l w a row = 1::key::rest`
    by simp[df_value_def,df_offer_def,LET_THM] >>
  `df_lookup 2 i old ds = SOME row` by simp[df_lookup_def] >>
  `(df_missing fs (df_required 1 2 i old fresh ds ss vs s pre post l r w a B) = [] <=>
    df_missing fs (df_request_facts l r B (df_rows 2 i old fresh ds ss)) = [] /\
    df_warrants fs vs s pre post l w row /\ df_replies fs vs s pre post l a row)`
    by (irule df_return_support >> simp[]) >>
  imp_res_tac dfg_reopen_select >>
  simp[df_run_receipt_iff] >>
  metis_tac[df_select_materialize,dfg_selected_support,dfg_installed_select]
QED
