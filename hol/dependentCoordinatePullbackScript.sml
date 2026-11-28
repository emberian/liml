Theory dependentCoordinatePullback
Ancestors
  dependentCoordinateProgram dependentCoordinateDescent dependentCoordinateFiber openImage list alist option pair arithmetic

(* A virtual row has an authored program for its length and one program
   per field. A trailing absent field may return NONE. This supports
   named views [name] and [name; value] without a sentinel value. *)
Definition dcv_get_def:
  dcv_get ts j = case oi_fetch ts j of NONE => DCPFail | SOME t => t
End

Definition dcv_cell_def:
  dcv_cell [] i j = DCPFail /\
  dcv_cell ((w,ts)::rows) 0 j = dcv_get ts j /\
  dcv_cell (h::rows) (SUC i) j = dcv_cell rows i j
End

Definition dcv_width_def:
  dcv_width [] i = DCPFail /\
  dcv_width ((w,ts)::rows) 0 = w /\
  dcv_width (h::rows) (SUC i) = dcv_width rows i
End

Definition dcv_front_def:
  dcv_front t [] = [(DCPConst 1,[t])] /\
  dcv_front t ((w,ts)::rows) = (w,t::TL ts)::rows
End

Definition dcv_rep_def:
  dcv_rep host (width,fields) values <=>
    ~NULL values /\ dcp_eval width host = SOME (LENGTH values) /\
    !j. dcp_eval (dcv_get fields j) host = oi_fetch values j
End

Triviality dcv_access:
  !virtual real. LIST_REL (dcv_rep host) virtual real ==>
    !i j. dcp_eval (dcv_width virtual i) host = OPTION_MAP LENGTH (oi_fetch real i) /\
          dcp_eval (dcv_cell virtual i j) host =
            OPTION_BIND (oi_fetch real i) (λr. oi_fetch r j)
Proof
  Induct >- (simp[dcv_width_def,dcv_cell_def,dcp_eval_def,oi_fetch_def]) >>
  gen_tac >> PairCases_on `h` >> Cases >> simp[dcv_rep_def] >> strip_tac >>
  Cases >> simp[dcv_width_def,dcv_cell_def,oi_fetch_def]
QED

Triviality dcv_front_rep:
  !virtual real. LIST_REL (dcv_rep host) virtual real /\ dcp_eval term host = SOME value ==>
    LIST_REL (dcv_rep host) (dcv_front term virtual) (dcp_focus value real)
Proof
  Cases
  >- (simp[dcv_front_def,dcp_focus_def,dcv_rep_def,dcp_eval_def] >>
      rpt strip_tac >> Cases_on `j` >> simp[dcv_get_def,oi_fetch_def,dcp_eval_def]) >>
  PairCases_on `h` >> Cases >> simp[dcv_rep_def] >> strip_tac >>
  Cases_on `h` >> gvs[dcp_focus_def,dcv_front_def,dcv_rep_def] >>
  Cases_on `h1` >> gvs[dcv_get_def,oi_fetch_def,dcp_eval_def] >>
  rpt strip_tac >> Cases_on `j` >> simp[dcv_get_def,oi_fetch_def] >>
  first_x_assum (qspec_then `SUC n` mp_tac) >> simp[oi_fetch_def,dcp_eval_def]
QED

(* In a then-expression, the argument changes the virtual candidate. Its
   failure still prevents the second operand, even when that operand would
   ignore the candidate. All other reads refer to the original source rows. *)
Definition dcv_pull_def:
  dcv_pull DCPFail v = DCPFail /\
  dcv_pull (DCPConst n) v = DCPConst n /\
  dcv_pull (DCPField i j) v = dcv_cell v i j /\
  dcv_pull (DCPLookup t p) v = DCPLookup t (dcv_pull p v) /\
  dcv_pull (DCPIf p q yes no) v =
    DCPIf (dcv_pull p v) (dcv_pull q v) (dcv_pull yes v) (dcv_pull no v) /\
  dcv_pull (DCPThen p q) v =
    (let a = dcv_pull p v in DCPIf a a (dcv_pull q (dcv_front a v)) DCPFail) /\
  dcv_pull (DCPOrElse p q) v = DCPOrElse (dcv_pull p v) (dcv_pull q v) /\
  dcv_pull DCPRows v = DCPConst (LENGTH v) /\
  dcv_pull (DCPWidth i) v = dcv_width v i
End

Theorem dcv_pull_correct:
  !p v target. LIST_REL (dcv_rep rows) v target ==>
    dcp_eval (dcv_pull p v) rows = dcp_eval p target
Proof
  Induct >> simp[dcv_pull_def,dcp_eval_def,dcv_access,LET_THM] >>
  rpt strip_tac >>
  qpat_assum `LIST_REL _ _ _` (fn h =>
    EVERY_ASSUM (fn th => assume_tac (MATCH_MP th h) handle HOL_ERR _ => ALL_TAC)) >>
  simp[] >> TRY (metis_tac[LIST_REL_LENGTH] >> NO_TAC) >>
  Cases_on `dcp_eval p target` >> simp[] >>
  first_x_assum irule >> irule dcv_front_rep >> simp[]
QED

Definition dcv_named_at_def:
  dcv_named_at channels k =
    case ALOOKUP channels k of NONE => DCPFail | SOME p => p
End

Definition dcv_schema_def:
  dcv_schema channels names =
    MAP (λk. let p = dcv_named_at channels k in
      (DCPOrElse (DCPIf p p (DCPConst 2) DCPFail) (DCPConst 1),[DCPConst k;p])) names
End

Triviality dcv_named_at_eval:
  dcp_eval (dcv_named_at channels k) rows =
    OPTION_BIND (ALOOKUP channels k) (λp. dcp_eval p rows)
Proof simp[dcv_named_at_def] >> Cases_on `ALOOKUP channels k` >> simp[dcp_eval_def]
QED

Triviality dcv_one_row:
  dcv_rep rows
    (DCPOrElse (DCPIf p p (DCPConst 2) DCPFail) (DCPConst 1),[DCPConst k;p])
    (dcc_row k (dcp_eval p rows))
Proof
  Cases_on `dcp_eval p rows` >> simp[dcv_rep_def,dcc_row_def,dcp_eval_def] >>
  Cases >> simp[dcv_get_def,oi_fetch_def,dcp_eval_def] >>
  Cases_on `n` >> simp[dcv_get_def,oi_fetch_def,dcp_eval_def]
QED

Theorem dcv_schema_realizes:
  !names. LIST_REL (dcv_rep rows) (dcv_schema channels names) (dcc_view channels names rows)
Proof
  Induct >> fs[dcv_schema_def,dcc_view_def,LET_THM,GSYM dcv_named_at_eval,dcv_one_row]
QED

Definition dcv_reindex_def:
  dcv_reindex channels names t = dcv_pull t (dcv_schema channels names)
End

(* This is a source transformation, valid on all histories. It preserves
   presence, missing fields and named rows even when the table is partial. *)
Theorem dcv_reindex_correct:
  dcp_eval (dcv_reindex channels names t) rows = dcp_eval t (dcc_view channels names rows)
Proof simp[dcv_reindex_def,dcv_pull_correct,dcv_schema_realizes]
QED

Definition dcv_fuse_def:
  dcv_fuse channels names next =
    MAP (λ(k,p). (k,dcv_reindex channels names p)) next
End

Theorem dcv_fused_lookup:
  !next. ALOOKUP (dcv_fuse channels names next) k =
    OPTION_MAP (dcv_reindex channels names) (ALOOKUP next k)
Proof
  Induct >> simp[dcv_fuse_def] >> gen_tac >> PairCases_on `h` >>
  fs[dcv_fuse_def] >> rw[]
QED

Theorem dcv_fused_views:
  dcc_view (dcv_fuse channels names next) keys rows =
  dcc_view next keys (dcc_view channels names rows)
Proof
  simp[dcc_view_def,MAP_EQ_f,dcv_fused_lookup] >> rpt strip_tac >>
  Cases_on `ALOOKUP next k` >> simp[dcv_reindex_correct,dcc_view_def]
QED

Theorem dcv_serial_pullback:
  dcp_eval (dcv_reindex channels names (dcv_reindex next keys t)) rows =
  dcp_eval (dcv_reindex (dcv_fuse channels names next) keys t) rows
Proof simp[dcv_reindex_correct,dcv_fused_views]
QED

Theorem dcv_read:
  dc_read ctx x (dcv_fuse channels names next) n =
  dc_read (λa. dcc_view channels names (ctx a)) x next n
Proof
  simp[dc_read_def,dcv_fused_lookup] >>
  Cases_on `ALOOKUP next n` >> simp[dcv_reindex_correct]
QED

Theorem dcv_candidate_filter:
  dc_candidates ctx domain (dcv_fuse channels names next) observed =
  dc_candidates (λx. dcc_view channels names (ctx x)) domain next observed
Proof simp[dc_candidates_def,dcv_read]
QED

Triviality dcv_split:
  dc_splits ctx live (dcv_reindex channels names p) =
  dc_splits (λa. dcc_view channels names (ctx a)) live p
Proof Cases_on `live` >> simp[dc_splits_def,dcv_reindex_correct]
QED

Theorem dcv_discriminator_filter:
  dc_discriminators ctx live (dcv_fuse channels names next) observed =
  dc_discriminators (λx. dcc_view channels names (ctx x)) live next observed
Proof
  Induct_on `next` >- simp[dc_discriminators_def,dcv_fuse_def] >>
  gen_tac >> PairCases_on `h` >> fs[dc_discriminators_def,dcv_fuse_def,dcv_split] >> rw[] >> fs[]
QED
