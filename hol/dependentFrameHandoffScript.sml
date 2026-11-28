Theory dependentFrameHandoff
Ancestors
  dependentFrame dependentFrameStatus dependentFrameDemand dependentFrameBranch
  dependentFrameKey dependentFrameWarrant list pair option arithmetic pred_set

(* The sender has no reply yet. Only literal evidence in the two keys and
   the selected endpoint warrants is live at this stage. Preparation still
   checks callback shape and seams against their source manifest. *)
Theorem df_issue_requirements:
  df_required 2 mode i old fresh ds ss vs start pre post l r w a B =
    let keys = df_term_facts l ++ df_term_facts r in
    case df_lookup mode i old ds of
      NONE => keys | SOME row => keys ++ df_warrant_facts vs start pre post l w row
Proof simp[df_required_def,LET_THM]
QED

Theorem df_issue_no_reply:
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B =
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w b B
Proof simp[df_run_def,df_emit_def,df_issue_requirements,LET_THM]
QED

Triviality dfh_missing_local:
  (!f. MEM f demands ==> (MEM f fs <=> MEM f gs)) ==>
  df_missing fs demands = df_missing gs demands
Proof
  `!xs. (!f. MEM f xs ==> (MEM f fs <=> MEM f gs)) ==>
    FILTER (\f. ~MEM f fs) xs = FILTER (\f. ~MEM f gs) xs`
    by (Induct >> simp[] >> rpt strip_tac >> Cases_on `MEM h fs` >> simp[] >>
        metis_tac[]) >>
  simp[df_missing_def] >> metis_tac[MEM_nub]
QED

Theorem df_issue_cut_locality:
  let demands = df_required 2 mode i old fresh ds ss vs start pre post l r w a B in
  (!f. MEM f demands ==> (MEM f fs <=> MEM f gs)) ==>
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B =
  df_run 2 k tape mode i old fresh ds ss gs vs start pre post l r w b B
Proof
  simp[LET_THM,df_run_def,df_issue_requirements,df_emit_def] >>
  strip_tac >> imp_res_tac dfh_missing_local >> simp[]
QED

Theorem df_issue_iff:
  (df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 7::offer) <=>
    df_prepare 2 k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
    mode <> 0 /\
    df_missing fs (df_required 2 mode i old fresh ds ss vs start pre post l r w a B) = [] /\
    ?row. df_lookup mode i old ds = SOME row /\ offer = df_offer vs start pre post l w row
Proof
  mp_tac (Q.INST [`ph` |-> `2`] (SIMP_RULE (srw_ss()) [LET_THM] df_prepare_tags)) >>
  simp[df_run_def,LET_THM] >> strip_tac >>
  simp[df_pending_def,df_facts_report_def,df_emit_def,NULL_EQ] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* The only new tape material on return is the six-word message that was
   issued. All original key, seam and shape checks still apply at reopen. *)
Theorem df_prepare_handoff:
  df_prepare 2 k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
  df_lookup mode i old ds = SOME row ==>
  df_prepare 3 k (tape ++ message) mode i old fresh ds ss vs start pre post l r w B =
    if message = df_offer vs start pre post l w row then [1] else [0]
Proof
  strip_tac >>
  `df_tape_ok 2 k tape mode i old ds vs start pre post l r w`
    by (qpat_x_assum `df_prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
        simp[df_prepare_def,LET_THM] >> rw[] >> gvs[]) >>
  `LENGTH tape = k` by fs[df_tape_ok_def] >>
  `df_tape_ok 3 k (tape ++ message) mode i old ds vs start pre post l r w <=>
   message = df_offer vs start pre post l w row`
    by (gvs[df_tape_ok_def,TAKE_APPEND1,DROP_APPEND1]) >>
  Cases_on `message = df_offer vs start pre post l w row` >>
  fs[df_prepare_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[]
QED

(* Issue and return may be checked in different vats, with a new fact
   table and the actual incoming reply supplied only by the second vat. *)
Theorem df_issue_return:
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 7::offer ==>
  ?row. df_lookup mode i old ds = SOME row /\
    offer = df_offer vs start pre post l w row /\
    df_prepare 3 k (tape ++ offer) mode i old fresh ds ss vs start pre post l r w B = [1] /\
    !gs reply. let missing = df_missing gs
                 (df_required 3 mode i old fresh ds ss vs start pre post l r w reply B) in
      df_run 3 k (tape ++ offer) mode i old fresh ds ss gs vs start pre post l r w reply B =
        if NULL missing then df_value vs start pre post l w reply row
        else df_facts_report missing
Proof
  rewrite_tac[df_issue_iff] >> strip_tac >> qexists_tac `row` >>
  `df_prepare 3 k (tape ++ offer) mode i old fresh ds ss vs start pre post l r w B = [1]`
    by metis_tac[df_prepare_handoff] >>
  simp[df_run_def,df_emit_def,LET_THM]
QED

Theorem df_altered_offer_rejected:
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 7::offer /\
  message <> offer ==>
  df_run 3 k (tape ++ message) mode i old fresh ds ss gs vs start pre post l r w reply B = [0]
Proof
  rewrite_tac[df_issue_iff] >> strip_tac >>
  `df_prepare 3 k (tape ++ message) mode i old fresh ds ss vs start pre post l r w B = [0]`
    by metis_tac[df_prepare_handoff] >>
  simp[df_run_def,df_pending_def,LET_THM]
QED

Triviality dfh_tape_offer:
  df_prepare 3 k tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
  df_lookup mode i old ds = SOME row ==>
  DROP k tape = df_offer vs start pre post l w row
Proof
  simp[df_prepare_def,df_tape_ok_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[]
QED

(* The return packet can stand on its own. Its first six data words are
   exactly the six words after the cut in the supplied archive. *)
Theorem df_return_offer:
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  DROP n tape = [k;src;dst;c;w0;w1]
Proof
  strip_tac >>
  `mode = 1 \/ mode = 2` by
    (Cases_on `mode = 0` >> Cases_on `2 < mode` >>
     fs[df_run_def,df_prepare_def,df_pending_def,LET_THM] >> decide_tac) >>
  `df_prepare 3 n tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
   ?row. df_lookup mode i old ds = SOME row /\
     df_value vs start pre post l w a row = [1;k;src;dst;c;w0;w1;a0;a1;v]`
    by metis_tac[df_run_receipt_iff] >>
  `DROP n tape = df_offer vs start pre post l w row` by metis_tac[dfh_tape_offer] >>
  mp_tac (Q.INST [`row` |-> `row`] df_offer_prefix) >>
  simp[]
QED

Theorem df_handoff_receipt_iff:
  df_run 2 k tape mode i old fresh ds ss fs vs start pre post l r w a B = 7::offer ==>
  ((?rest. df_run 3 k (tape ++ offer) mode i old fresh ds ss gs vs start pre post l r w reply B =
           1::rest) <=>
   df_missing gs (df_required 3 mode i old fresh ds ss vs start pre post l r w reply B) = [])
Proof
  disch_then (strip_assume_tac o MATCH_MP df_issue_return) >>
  qpat_x_assum `!gs reply. _` (qspecl_then [`gs`,`reply`] mp_tac) >>
  simp[LET_THM,NULL_EQ] >> rw[] >> simp[df_facts_report_def,df_value_def,LET_THM]
QED
