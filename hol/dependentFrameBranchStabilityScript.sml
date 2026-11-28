Theory dependentFrameBranchStability
Ancestors
  dependentFrameBranch dependentFrameDemand requestGrowth requestGrowthSeam requestGrowthQuotient
  list pair alist option arithmetic

(* Rechecking must preserve the identity of the first conflicting seam.
   Comparing just whether a conflict exists would lose that diagnostic. *)
Triviality df_first_bad_cong:
  !xs. (!s. MEM s xs ==> (p s <=> q s)) ==> rg_first_bad p xs = rg_first_bad q xs
Proof
  Induct >> simp[rg_first_bad_def] >> rpt strip_tac >>
  `p h = q h` by metis_tac[] >> simp[] >> metis_tac[]
QED

Triviality df_agrees_cong:
  (!u. ALOOKUP old (FST s) = SOME u ==>
       (rg_body_ok fs vs l B (SND u) <=> rg_body_ok gs vs l B (SND u))) /\
  (!v. ALOOKUP ds (SND s) = SOME v ==>
       (rg_body_ok fs vs l B (SND v) <=> rg_body_ok gs vs l B (SND v))) ==>
  (rg_agrees (rg_seam_ok fs vs l B) old ds s <=>
   rg_agrees (rg_seam_ok gs vs l B) old ds s)
Proof
  strip_tac >> Cases_on `ALOOKUP ds (SND s)` >>
  Cases_on `ALOOKUP old (FST s)` >> simp[rg_agrees_def,rg_seam_ok_def]
QED

Triviality df_plan_cong:
  (!row. MEM row (MAP SND (old ++ ds)) ==>
         (rg_body_ok fs vs l B (SND row) <=> rg_body_ok gs vs l B (SND row))) ==>
  rg_plan (rg_body_ok fs vs l B) (rg_seam_ok fs vs l B) old fresh ds ss =
  rg_plan (rg_body_ok gs vs l B) (rg_seam_ok gs vs l B) old fresh ds ss
Proof
  strip_tac >>
  `!i row. MEM (i,row) old \/ MEM (i,row) ds ==>
      (rg_body_ok fs vs l B (SND row) <=> rg_body_ok gs vs l B (SND row))`
    by (fs[MEM_MAP] >> metis_tac[SND,MEM_APPEND]) >>
  `EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) (old ++ ds) =
   EVERY (\b. rg_body_ok gs vs l B (SND (SND b))) (old ++ ds)`
    by (pure_rewrite_tac[EVERY_MEM] >> BETA_TAC >> fs[MEM_MAP] >> metis_tac[MEM_APPEND]) >>
  `rg_first_bad (rg_agrees (rg_seam_ok fs vs l B) old ds) ss =
   rg_first_bad (rg_agrees (rg_seam_ok gs vs l B) old ds) ss`
    by (irule df_first_bad_cong >> rpt strip_tac >> irule df_agrees_cong >>
        metis_tac[ALOOKUP_MEM]) >>
  pure_rewrite_tac[rg_plan_def] >> asm_rewrite_tac[]
QED

Triviality df_incident_cong:
  ALOOKUP ds i = SOME chosen /\
  (!row. MEM row (chosen :: rg_incident old ss i) ==>
         (rg_body_ok fs vs l B (SND row) <=> rg_body_ok gs vs l B (SND row))) ==>
  rg_first_bad (\s. SND s <> i \/ rg_agrees (rg_seam_ok fs vs l B) old ds s) ss =
  rg_first_bad (\s. SND s <> i \/ rg_agrees (rg_seam_ok gs vs l B) old ds s) ss
Proof
  strip_tac >> irule df_first_bad_cong >> Cases >> simp[] >>
  rpt strip_tac >> Cases_on `r = i` >> simp[] >> gvs[] >>
  irule df_agrees_cong >> simp[] >>
  metis_tac[rg_incident_mem,ALOOKUP_MEM]
QED

Theorem df_select_cong:
  (!row. MEM row (df_rows mode i old fresh ds ss) ==>
         (rg_body_ok fs vs l B (SND row) <=> rg_body_ok gs vs l B (SND row))) ==>
  df_select mode i old fresh ds ss fs vs l B =
  df_select mode i old fresh ds ss gs vs l B
Proof
  Cases_on `2 < mode` >> simp[df_select_def,LET_THM] >>
  Cases_on `rg_shape old fresh ds ss` >> simp[] >>
  Cases_on `mode = 0` >> gvs[df_rows_def]
  >- (strip_tac >> irule df_plan_cong >> simp[] >> first_assum ACCEPT_TAC) >>
  Cases_on `mode = 1` >> gvs[df_lookup_def]
  >- (Cases_on `ALOOKUP old i` >> simp[]) >>
  `mode = 2` by decide_tac >> gvs[df_lookup_def,rg_fresh_def] >>
  Cases_on `MEM i fresh` >> simp[] >> Cases_on `ALOOKUP ds i` >> simp[] >>
  rpt strip_tac >>
  imp_res_tac (SIMP_RULE (srw_ss()) [] df_incident_cong) >> simp[]
QED

Triviality df_materialized_rows:
  df_missing fs (df_request_facts l r B rows) = [] ==>
  !row. MEM row rows ==>
     (rg_body_ok fs vs l B (SND row) <=>
      rg_body_ok (df_request_facts l r B rows) vs l B (SND row))
Proof
  simp[df_request_support,EVERY_MEM] >> strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM,EVERY_MEM] df_request_self_support) >>
  metis_tac[rg_body_recheck]
QED

(* Installing the exact static demand makes the owner's diagnostic at the
   receiving cut identical to evaluation in the stored request manifest. *)
Theorem df_select_materialize:
  df_missing fs (df_request_facts l r B (df_rows mode i old fresh ds ss)) = [] ==>
  df_select mode i old fresh ds ss fs vs l B =
  df_select mode i old fresh ds ss
    (df_request_facts l r B (df_rows mode i old fresh ds ss)) vs l B
Proof
  strip_tac >> irule df_select_cong >> metis_tac[df_materialized_rows]
QED
