Theory dependentFrameBranch
Ancestors
  requestGrowth requestGrowthLaws requestGrowthCover requestGrowthSeam
  requestGrowthQuotient requestTicketMove list pair alist option

Definition df_lookup_def:
  df_lookup (mode:num) (selected:num) old donors =
    if mode = 1 then ALOOKUP old selected
    else if mode = 2 then ALOOKUP donors selected else NONE
End

(* Supply literals for just the source programs the selected mode may
   inspect. A missing fresh row suspends before checking any old callback. *)
Definition df_rows_def:
  df_rows mode selected old fresh donors seams =
    if mode = 0 then MAP SND (old ++ donors)
    else if mode = 1 then
      case df_lookup mode selected old donors of NONE => [] | SOME row => [row]
    else if mode = 2 /\ MEM selected fresh then
      case df_lookup mode selected old donors of
        NONE => [] | SOME row => row :: rg_incident old seams selected
    else []
End

(* Branch selection reports a structural result before any dynamic
   endpoint warrant or reply is consumed by rq_move. Key checking is
   shared by the frame owner with the dependent telescope check. *)
Definition df_select_def:
  df_select mode selected old fresh donors seams fs vs l B =
    if 2n < mode then [2n] else
    if rg_shape old fresh donors seams then
      let body_ok = rg_body_ok fs vs l B ;
          ok = rg_seam_ok fs vs l B
      in if mode = 0 then rg_plan body_ok ok old fresh donors seams
         else if mode = 1 then
           case df_lookup mode selected old donors of
             NONE => [0] | SOME row => if body_ok (SND row) then [1] else [0]
         else rg_fresh body_ok ok (K [1]) selected old fresh donors seams
    else [0]
End

Theorem df_fresh_materialize:
  rg_fresh body_ok ok resume i old fresh donors seams =
  let status = rg_fresh body_ok ok (K [1]) i old fresh donors seams in
    if status = [1] then
      case ALOOKUP donors i of NONE => [0] | SOME row => resume row
    else status
Proof
  simp[rg_fresh_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Triviality df_untyped_refuses:
  ~rg_body_ok fs vs l B (SND row) ==>
  rg_resume fs vs start pre post l r w a B row = [0]
Proof
  simp[rg_body_ok_def,rg_resume_def,rq_move_def,LET_THM]
QED

(* Compile the selection and the active continuation separately. This
   equality includes all missing/conflict/refusal responses and records
   the original cut, both clock fragments, warrant and reply at resume. *)
Theorem df_select_replay:
  rg_keys fs vs l r B ==>
  rg_run mode i old fresh donors seams fs vs start pre post l r w a B =
  let status = df_select mode i old fresh donors seams fs vs l B in
    if mode <> 0 /\ status = [1] then
      case df_lookup mode i old donors of
        NONE => [0] | SOME row => rg_resume fs vs start pre post l r w a B row
    else status
Proof
  strip_tac >> Cases_on `2 < mode` >> Cases_on `rg_shape old fresh donors seams` >>
  simp[rg_run_def,df_select_def,LET_THM] >>
  Cases_on `mode = 0` >> simp[] >> Cases_on `mode = 1` >> simp[]
  >- (simp[df_lookup_def] >> Cases_on `ALOOKUP old i` >> simp[] >>
      Cases_on `rg_body_ok fs vs l B (SND x)` >> simp[df_untyped_refuses]) >>
  `mode = 2` by decide_tac >> simp[df_lookup_def] >>
  MATCH_ACCEPT_TAC (SIMP_RULE pure_ss [LET_THM] df_fresh_materialize)
QED

Theorem df_selected_has_row:
  mode <> 0 /\ df_select mode i old fresh donors seams fs vs l B = [1] ==>
  ?row. df_lookup mode i old donors = SOME row /\
        MEM row (df_rows mode i old fresh donors seams) /\
        rg_body_ok fs vs l B (SND row)
Proof
  Cases_on `2 < mode` >> Cases_on `rg_shape old fresh donors seams` >>
  simp[df_select_def,LET_THM] >> Cases_on `mode = 0` >> simp[] >>
  Cases_on `mode = 1` >> simp[df_rows_def,df_lookup_def]
  >- (Cases_on `ALOOKUP old i` >> simp[] >> BasicProvers.every_case_tac >> fs[]) >>
  `mode = 2` by decide_tac >> simp[rg_fresh_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem df_selected_resume:
  rg_keys fs vs l r B /\ mode <> 0 /\
  df_select mode i old fresh donors seams fs vs l B = [1] ==>
  ?row. df_lookup mode i old donors = SOME row /\
        MEM row (df_rows mode i old fresh donors seams) /\
        rg_body_ok fs vs l B (SND row) /\
        rg_run mode i old fresh donors seams fs vs start pre post l r w a B =
        rq_move fs vs start pre (post ++ FST row) l r w a (SND row) B
Proof
  strip_tac >> drule_all df_selected_has_row >> strip_tac >>
  qexists_tac `row` >> simp[] >>
  drule df_select_replay >> simp[LET_THM,rg_resume_def]
QED

