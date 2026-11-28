Theory requestGrowthLaws
Ancestors
  requestGrowth requestGrowthCover requestGrowthSeam requestTicketMoveLaws
  requestTicketMove requestTransport residentConversion residentConvertedTyping
  residentChecker list pair alist option

Theorem rg_first_bad_none:
  !xs. rg_first_bad p xs = NONE <=> EVERY p xs
Proof Induct >> simp[rg_first_bad_def] >> rw[]
QED

Theorem rg_first_bad_some:
  !xs s. rg_first_bad p xs = SOME s <=>
    ?pre post. xs = pre ++ s::post /\ EVERY p pre /\ ~p s
Proof
  Induct
  >- simp[rg_first_bad_def]
  >> rpt gen_tac >> Cases_on `p h` >> simp[rg_first_bad_def] >> eq_tac
  >> strip_tac >> gvs[]
  >- (qexistsl_tac [`h::pre`,`post`] >> simp[])
  >- (Cases_on `pre` >> gvs[] >> metis_tac[])
  >- (qexistsl_tac [`[]`,`xs`] >> simp[])
  >> Cases_on `pre` >> fs[]
QED

Theorem rg_plan_ready:
  rg_plan body_pred ok old fresh donors seams = [1] <=>
    EVERY (\b. body_pred (SND (SND b))) (old ++ donors) /\
    EVERY (rg_agrees ok old donors) seams /\ rg_missing fresh donors = []
Proof
  Cases_on `rg_first_bad (rg_agrees ok old donors) seams` >>
  simp[rg_plan_def,LET_THM,GSYM rg_first_bad_none] >> rw[] >> fs[NULL_EQ] >>
  TRY (PairCases_on `x` >> fs[]) >> metis_tac[]
QED

Theorem rg_plan_missing:
  rg_plan body_pred ok old fresh donors seams = 3::holes <=>
    EVERY (\b. body_pred (SND (SND b))) (old ++ donors) /\
    EVERY (rg_agrees ok old donors) seams /\
    holes = rg_missing fresh donors /\ holes <> []
Proof
  Cases_on `rg_first_bad (rg_agrees ok old donors) seams` >>
  simp[rg_plan_def,LET_THM,GSYM rg_first_bad_none] >> rw[] >> fs[NULL_EQ] >>
  TRY (PairCases_on `x` >> fs[]) >> metis_tac[]
QED

Theorem rg_plan_conflict:
  rg_plan body_pred ok old fresh donors seams = [4;i;j] <=>
    EVERY (\b. body_pred (SND (SND b))) (old ++ donors) /\
    ?pre post. seams = pre ++ (i,j)::post /\
      EVERY (rg_agrees ok old donors) pre /\ ~rg_agrees ok old donors (i,j)
Proof
  simp[GSYM rg_first_bad_some] >>
  Cases_on `rg_first_bad (rg_agrees ok old donors) seams` >>
  simp[rg_plan_def,LET_THM] >> rw[] >> PairCases_on `x` >> fs[]
QED

Theorem rg_ready_exact:
  rg_run 0 selected old fresh donors seams fs vs start pre post l r w a B = [1] <=>
    rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\
    EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) (old ++ donors) /\
    EVERY (rg_agrees (rg_seam_ok fs vs l B) old donors) seams /\
    rg_missing fresh donors = []
Proof
  Cases_on `rg_shape old fresh donors seams` >> Cases_on `rg_keys fs vs l r B` >>
  simp[rg_run_def,LET_THM,rg_plan_ready]
QED

Theorem rg_request_only_holes:
  rg_run 0 selected old fresh donors seams fs vs start pre post l r w a B = 3::holes ==>
  !i. MEM i holes <=> MEM i fresh /\ ALOOKUP donors i = NONE
Proof
  simp[rg_run_def,LET_THM] >> rw[] >> fs[rg_plan_missing,rg_missing_lookup]
QED

Theorem rg_old_preserved:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\
  ALOOKUP old i = SOME row ==>
  rg_run 1 i old fresh donors seams fs vs start pre post l r w a B =
    rg_resume fs vs start pre post l r w a B row
Proof simp[rg_run_def,LET_THM]
QED

Theorem rg_fresh_hole:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\
  MEM j (rg_missing fresh donors) ==>
  rg_run 2 j old fresh donors seams fs vs start pre post l r w a B = [3;j]
Proof simp[rg_missing_lookup,rg_run_def,rg_fresh_def,LET_THM]
QED

Theorem rg_fresh_local:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\
  MEM j fresh /\ ALOOKUP donors j = SOME row /\ rg_body_ok fs vs l B (SND row) /\
  EVERY (\s. SND s <> j \/ rg_agrees (rg_seam_ok fs vs l B) old donors s) seams ==>
  rg_run 2 j old fresh donors seams fs vs start pre post l r w a B =
    rg_resume fs vs start pre post l r w a B row
Proof simp[rg_run_def,rg_fresh_def,LET_THM,GSYM rg_first_bad_none]
QED

Theorem rg_ready_branches:
  rg_run 0 query old fresh donors seams fs vs start pre post l r w a B = [1] ==>
  (!i row. ALOOKUP old i = SOME row ==>
    rg_run 1 i old fresh donors seams fs vs start pre post l r w a B =
    rg_resume fs vs start pre post l r w a B row) /\
  (!j row. ALOOKUP donors j = SOME row ==>
    rg_run 2 j old fresh donors seams fs vs start pre post l r w a B =
    rg_resume fs vs start pre post l r w a B row)
Proof
  simp[rg_ready_exact,EVERY_MEM] >> strip_tac >> conj_tac
  >- metis_tac[rg_old_preserved]
  >> rpt strip_tac >> irule rg_fresh_local >>
  `MEM (j,row) donors` by metis_tac[ALOOKUP_MEM] >>
  fs[rg_shape_def,EVERY_MEM] >>
  `MEM j (MAP FST donors)` by (simp[MEM_MAP] >> metis_tac[FST]) >>
  simp[rg_shape_def,EVERY_MEM] >> metis_tac[SND,MEM_APPEND]
QED

(* Selecting either name of a glued case gives the entire same response.
   The comparison also includes current-cut refusal and the exact clock. *)
Theorem rg_ready_seam_service:
  rg_run 0 query old fresh donors seams fs vs start pre post l r w a B = [1] /\
  MEM (i,j) seams ==>
  rg_run 1 i old fresh donors seams fs vs start pre post l r w a B =
  rg_run 2 j old fresh donors seams fs vs start pre post l r w a B
Proof
  strip_tac >> imp_res_tac rg_ready_branches >>
  fs[rg_ready_exact,EVERY_MEM] >>
  drule_all rg_total_seams >> strip_tac >>
  rename1 `ALOOKUP old i = SOME row1` >> rename1 `ALOOKUP donors j = SOME row2` >>
  qpat_x_assum `!e. MEM e seams ==> _` (qspec_then `(i,j)` mp_tac) >>
  simp[rg_agrees_def] >> strip_tac >>
  qpat_x_assum `!row i. ALOOKUP old i = SOME row ==> _` (qspecl_then [`row1`,`i`] mp_tac) >>
  qpat_x_assum `!row j. ALOOKUP donors j = SOME row ==> _` (qspecl_then [`row2`,`j`] mp_tac) >>
  simp[] >> rpt strip_tac >> asm_rewrite_tac[] >>
  PairCases_on `row1` >> PairCases_on `row2` >> gvs[rg_resume_def] >>
  irule rg_seam_resume >> first_assum ACCEPT_TAC
QED
