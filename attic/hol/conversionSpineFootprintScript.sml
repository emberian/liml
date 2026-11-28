Theory conversionSpineFootprint
Ancestors
  conversionSpineRegraft conversionSpineReplay conversionSpine dependentFrameRepair
  dependentFrame dependentFrameDemand dependentFrameHandoff dependentFrameWarrant
  dependentFrameBranch list pair pred_set option arithmetic

Definition dsf_required_def:
  dsf_required vs start ph p e a =
    df_required ph e.ds_mode e.ds_case e.ds_old e.ds_fresh e.ds_donors
      e.ds_seams vs start p.ds_clock e.ds_post p.ds_key e.ds_target
      p.ds_warrant a e.ds_type
End

Definition dsf_need_def:
  dsf_need vs start (DSPAt p) (DSPIssue e) = dsf_required vs start 2 p e 0 /\
  dsf_need vs start (DSPSent p saved offer) (DSPReturn e a) =
    dsf_required vs start 3 p e a /\
  dsf_need vs start (DSPAt p) (DSPReturn e a) = [] /\
  dsf_need vs start (DSPSent p saved offer) (DSPIssue e) = []
End

Theorem dsf_issue_facts:
  dsp_row e = SOME row ==>
  dsf_need vs start (DSPAt p) (DSPIssue e) =
    df_term_facts p.ds_key ++ df_term_facts e.ds_target ++
    df_warrant_facts vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row
Proof simp[dsf_need_def,dsf_required_def,df_issue_requirements,dsp_row_def,LET_THM]
QED

Theorem dsf_return_facts:
  dsp_row e = SOME row ==>
  dsf_need vs start (DSPSent p saved offer) (DSPReturn e a) =
    df_request_facts p.ds_key e.ds_target e.ds_type
      (df_rows e.ds_mode e.ds_case e.ds_old e.ds_fresh e.ds_donors e.ds_seams) ++
    df_warrant_facts vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row ++
    df_reply_facts vs start p.ds_clock e.ds_post p.ds_key a row
Proof simp[dsf_need_def,dsf_required_def,df_required_def,dsp_row_def,LET_THM]
QED

Triviality dsf_call_now:
  df_live_result words /\ dsp_call df_run vs start old ph k wit p e a = words ==>
  dsp_call df_run vs start now ph k wit p e a =
    if df_missing now (dsf_required vs start ph p e a) = [] then words
    else df_facts_report (df_missing now (dsf_required vs start ph p e a))
Proof
  simp[dsf_required_def,dsp_call_def] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM,NULL_EQ] df_run_recheck]
QED

Triviality dsf_call_issue:
  dsp_call df_run vs start old 2 k wit p e a = 7::offer ==>
  dsp_call df_run vs start now 2 k wit p e a =
    if set (dsf_required vs start 2 p e a) SUBSET set now then 7::offer
    else df_facts_report (df_missing now (dsf_required vs start 2 p e a))
Proof
  strip_tac >>
  mp_tac (Q.INST [`words` |-> `7::offer`,`ph` |-> `2`] dsf_call_now) >>
  simp[df_live_result_def,df_missing_empty]
QED

Triviality dsf_call_return:
  dsp_call df_run vs start old 3 k wit p e a =
     df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row ==>
  dsp_call df_run vs start now 3 k wit p e a =
    if set (dsf_required vs start 3 p e a) SUBSET set now then
      df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row
    else df_facts_report (df_missing now (dsf_required vs start 3 p e a))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`words` |-> `df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row`,
     `ph` |-> `3`] dsf_call_now) >>
  simp[df_live_result_def,df_value_def,df_missing_empty,LET_THM]
QED

Triviality dsf_issue_now:
  dsp_step df_run vs start old (DSPAt p) (DSPIssue e) =
    (obs,DSPSent u saved msg) ==>
  (FST (dsp_step df_run vs start now (DSPAt p) (DSPIssue e)) = obs <=>
    set (dsf_required vs start 2 p e 0) SUBSET set now) /\
  (FST (dsp_step df_run vs start now (DSPAt p) (DSPIssue e)) = obs ==>
   SND (dsp_step df_run vs start now (DSPAt p) (DSPIssue e)) = DSPSent u saved msg)
Proof
  simp_tac bool_ss [dsp_issued] >> strip_tac >>
  drule dsf_call_issue >> disch_then (qspec_then `now` assume_tac) >>
  gvs[dsp_step_def,dsf_need_def,dsp_wire_def,LET_THM] >>
  rw[] >> gvs[df_facts_report_def]
QED

Triviality dsf_return_now:
  dsp_step df_run vs start old (DSPSent p saved msg) (DSPReturn e a) =
    (obs,DSPAt u) ==>
  (FST (dsp_step df_run vs start now (DSPSent p saved msg) (DSPReturn e a)) = obs <=>
    set (dsf_required vs start 3 p e a) SUBSET set now) /\
  (FST (dsp_step df_run vs start now (DSPSent p saved msg) (DSPReturn e a)) = obs ==>
   SND (dsp_step df_run vs start now (DSPSent p saved msg) (DSPReturn e a)) = DSPAt u)
Proof
  simp_tac bool_ss [dsp_returned] >> strip_tac >>
  drule dsf_call_return >> disch_then (qspec_then `now` assume_tac) >>
  Cases_on `set (dsf_required vs start 3 p e a) SUBSET set now` >>
  gvs[dsp_step_def,dsf_need_def,dsp_wire_def,LET_THM] >>
  rw[] >> gvs[df_facts_report_def,df_value_def,LET_THM]
QED

(* Once the original attempt changes phase, its wire observation forces
   the same residual state. A missing fact changes that very observation. *)
Theorem dsf_step_need:
  dsp_step df_run vs start old s opn = (obs,t) /\ t <> s ==>
  (FST (dsp_step df_run vs start now s opn) = obs <=>
   set (dsf_need vs start s opn) SUBSET set now) /\
  (FST (dsp_step df_run vs start now s opn) = obs ==>
   SND (dsp_step df_run vs start now s opn) = t)
Proof
  Cases_on `s` >> Cases_on `opn` >> Cases_on `t` >>
  simp[dsf_need_def] >>
  TRY (metis_tac[dsf_issue_now] ORELSE metis_tac[dsf_return_now]) >>
  simp[dsp_step_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* Each entry belongs to the physical attempt which checked it. A return
   may reuse a fact checked at send time; it still needs that fact in the
   receiving database. A stopped attempt makes this positive profile
   undefined; exact observation replay remains available at that cut. *)
Definition dsf_profile_def:
  dsf_profile vs start old edit n s [] = SOME [] /\
  dsf_profile vs start old edit n s (i::is) =
    let t = SND (dsa_frame_step vs start old edit n s i) in
      if t = s then NONE else
        OPTION_MAP (CONS (n,dsf_need vs start s (edit n i)))
                   (dsf_profile vs start old edit (SUC n) t is)
End

Triviality dsf_record_cons:
  f n s i = (a,t) /\ g n s i = (b,u) ==>
  (dsa_record f n s (i::is) = dsa_record g n s (i::is) <=>
   a = b /\ dsa_record f (SUC n) t is = dsa_record g (SUC n) u is)
Proof
  rw[dsa_record_def] >>
  Cases_on `dsa_record f (SUC n) t is` >> Cases_on `dsa_record g (SUC n) u is` >>
  simp[] >> metis_tac[]
QED

Triviality dsf_cut_need:
  dsa_frame_step vs start old edit n s i = (a,t) /\
  dsa_frame_step vs start now edit n s i = (b,u) /\ t <> s ==>
  (b = a <=> set (dsf_need vs start s (edit n i)) SUBSET set (now n)) /\
  (b = a ==> u = t)
Proof
  simp[dsa_frame_step_def] >> strip_tac >>
  drule_all dsf_step_need >> disch_then (qspec_then `now n` mp_tac) >> simp[]
QED

Theorem dsf_record_iff:
  !is n s profile. dsf_profile vs start old edit n s is = SOME profile ==>
  (dsa_record (dsa_frame_step vs start now edit) n s is =
   dsa_record (dsa_frame_step vs start old edit) n s is <=>
   EVERY (λ(j,ds). set ds SUBSET set (now j)) profile)
Proof
  Induct >- simp[dsf_profile_def,dsa_record_def] >>
  rpt gen_tac >>
  Cases_on `dsa_frame_step vs start old edit n s h` >>
  rename1 `dsa_frame_step vs start old edit n s h = (a,t)` >>
  Cases_on `dsa_frame_step vs start now edit n s h` >>
  rename1 `dsa_frame_step vs start now edit n s h = (b,u)` >>
  simp[dsf_profile_def] >> Cases_on `t = s` >> simp[] >>
  Cases_on `dsf_profile vs start old edit (SUC n) t is` >> simp[] >> strip_tac >> gvs[] >>
  `(b = a <=> set (dsf_need vs start s (edit n h)) SUBSET set (now n)) /\
   (b = a ==> u = t)` by
    (qpat_x_assum `dsa_frame_step _ _ now _ _ _ _ = _` (fn fresh =>
      qpat_x_assum `dsa_frame_step _ _ old _ _ _ _ = _` (fn prior =>
        qpat_x_assum `t <> s` (fn moved =>
          ACCEPT_TAC (MATCH_MP dsf_cut_need (CONJ prior (CONJ fresh moved))))))) >>
  qpat_x_assum `dsa_frame_step _ _ now _ _ _ _ = _` (fn fresh =>
    qpat_x_assum `dsa_frame_step _ _ old _ _ _ _ = _` (fn prior =>
      mp_tac (MATCH_MP dsf_record_cons (CONJ fresh prior)))) >>
  strip_tac >>
  first_x_assum (qspecl_then [`SUC n`,`t`,`x`] mp_tac) >>
  Cases_on `a = b` >> gvs[]
QED

Definition dsf_facts_at_def:
  dsf_facts_at n batch = MAP SND (FILTER (λp. FST p = n) batch)
End

Definition dsf_footprint_def:
  dsf_footprint profile = FLAT (MAP (λ(j,ds). MAP (λf. (j,f)) ds) profile)
End

Definition dsf_debt_def:
  dsf_debt now profile =
    nub (FILTER (λ(j,f). ~MEM f (now j)) (dsf_footprint profile))
End

Triviality dsf_facts_at_mem:
  MEM f (dsf_facts_at j batch) <=> MEM (j,f) batch
Proof
  simp[dsf_facts_at_def,MEM_MAP,MEM_FILTER] >> eq_tac >> rw[] >>
  metis_tac[PAIR,FST,SND]
QED

Triviality dsf_footprint_mem:
  !profile. MEM (j,f) (dsf_footprint profile) <=>
            ?ds. MEM (j,ds) profile /\ MEM f ds
Proof
  Induct >> simp[dsf_footprint_def] >> gen_tac >> PairCases_on `h` >>
  fs[dsf_footprint_def,MEM_MAP] >> metis_tac[]
QED

Theorem dsf_debt_exact:
  MEM (j,f) (dsf_debt now profile) <=>
  (?ds. MEM (j,ds) profile /\ MEM f ds) /\ ~MEM f (now j)
Proof simp[dsf_debt_def,dsf_footprint_mem,MEM_nub,MEM_FILTER] >> metis_tac[]
QED

(* A candidate donation can repair multiple independent cuts. The least
   such donation is finite and attributes repeated demands to the cut
   where they are spent. Other facts and their order can change freely. *)
Theorem dsf_donation_iff:
  dsf_profile vs start old edit n s commands = SOME profile ==>
  (dsa_record (dsa_frame_step vs start (λj. dsf_facts_at j batch ++ now j) edit) n s commands =
   dsa_record (dsa_frame_step vs start old edit) n s commands <=>
   set (dsf_debt now profile) SUBSET set batch)
Proof
  strip_tac >> drule dsf_record_iff >>
  disch_then (qspec_then `λj. dsf_facts_at j batch ++ now j` mp_tac) >>
  simp[] >> disch_then SUBST1_TAC >>
  simp[EVERY_MEM,FORALL_PROD,SUBSET_DEF,dsf_debt_exact,dsf_facts_at_mem] >> metis_tac[]
QED

Theorem dsf_replay_least:
  dsf_profile vs start old edit n s commands = SOME profile /\
  dsa_record (dsa_frame_step vs start old edit) n s commands = (archive,dst) ==>
  (dsa_run (dsa_frame_step vs start (λj. dsf_facts_at j batch ++ now j) edit) n s archive =
      (archive,dst,NONE) <=>
   set (dsf_debt now profile) SUBSET set batch)
Proof
  strip_tac >>
  `MAP FST archive = commands` by metis_tac[dsa_record_commands,FST] >>
  simp[dsa_success] >> metis_tac[dsf_donation_iff]
QED
