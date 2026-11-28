Theory requestGrowthCopy
Ancestors
  requestGrowthExtension requestGrowthLaws requestGrowthCover requestGrowthSeam
  requestGrowth list pair alist option

(* Recover the complete suspended row at an old endpoint. A candidate can
   only fill an outstanding target incident to that endpoint. The owner
   still checks the row and every incident seam at the current cut. *)
Definition rg_copy_from_def:
  rg_copy_from i j old fresh ds ss =
    if MEM (i,j) ss /\ MEM j (rg_missing fresh ds) then
      OPTION_MAP (\row. (j,row)::ds) (ALOOKUP old i)
    else NONE
End

Theorem rg_copy_candidate:
  rg_copy_from i j old fresh ds ss = SOME next <=>
  MEM (i,j) ss /\ MEM j (rg_missing fresh ds) /\
  ?row. ALOOKUP old i = SOME row /\ next = (j,row)::ds
Proof
  Cases_on `ALOOKUP old i` >> simp[rg_copy_from_def] >> rw[] >> metis_tac[]
QED

Definition rg_incident_fits_def:
  rg_incident_fits ok old j row ss <=>
    !i. MEM (i,j) ss ==> ?other. ALOOKUP old i = SOME other /\ ok other row
End

Triviality rgc_one_seam:
  ALOOKUP ds j = NONE ==>
  (rg_agrees ok old ((j,row)::ds) (i,k) <=>
   rg_agrees ok old ds (i,k) /\
   (k <> j \/ ?other. ALOOKUP old i = SOME other /\ ok other row))
Proof
  Cases_on `k = j` >> Cases_on `ALOOKUP old i` >>
  simp[rg_agrees_def,ALOOKUP_def]
QED

Triviality rgc_all_seams:
  ALOOKUP ds j = NONE ==>
  (EVERY (rg_agrees ok old ((j,row)::ds)) ss <=>
   EVERY (rg_agrees ok old ds) ss /\ rg_incident_fits ok old j row ss)
Proof
  strip_tac >> simp[EVERY_MEM,FORALL_PROD,rgc_one_seam,rg_incident_fits_def] >>
  metis_tac[]
QED

Triviality rgc_partial_plan:
  rg_partial (rg_plan body ok old fresh ds ss) <=>
  EVERY (\b. body (SND (SND b))) (old ++ ds) /\ EVERY (rg_agrees ok old ds) ss
Proof
  simp[rg_partial_def,rg_plan_ready,rg_plan_missing] >> metis_tac[]
QED

(* The criterion is exact even before the family is total. An incompatible
   prior row cannot be laundered by copying another row into an empty case. *)
Theorem rg_copy_admission:
  rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\ MEM j (rg_missing fresh ds) ==>
  (rg_partial (rg_run 0 q old fresh ((j,row)::ds) ss fs vs start pre post l r w a B) <=>
   rg_partial (rg_run 0 q old fresh ds ss fs vs start pre post l r w a B) /\
   rg_body_ok fs vs l B (SND row) /\ rg_incident_fits (rg_seam_ok fs vs l B) old j row ss)
Proof
  strip_tac >> `rg_shape old fresh ((j,row)::ds) ss` by metis_tac[rg_supply_hole] >>
  fs[rg_missing_lookup] >> simp[rg_run_def,LET_THM,rgc_partial_plan,rgc_all_seams] >>
  metis_tac[]
QED

Triviality rgc_selected:
  rg_incident_fits ok old j row ss ==>
  EVERY (\s. SND s <> j \/ rg_agrees ok old ((j,row)::ds) s) ss
Proof
  simp[rg_incident_fits_def,EVERY_MEM,FORALL_PROD,rg_agrees_def,ALOOKUP_def] >>
  rpt strip_tac >> res_tac >> simp[]
QED

(* The equality is between complete responses. Both sides consult the
   live ports with the same warrant, reply, callback and actual clock. *)
Theorem rg_copy_service:
  rg_copy_from i j old fresh ds ss = SOME next /\
  rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\
  ALOOKUP old i = SOME row /\ rg_body_ok fs vs l B (SND row) /\
  rg_incident_fits (rg_seam_ok fs vs l B) old j row ss ==>
  rg_run 2 j old fresh next ss fs vs start pre post l r w a B =
    rg_resume fs vs start pre post l r w a B row /\
  rg_run 2 j old fresh next ss fs vs start pre post l r w a B =
    rg_run 1 i old fresh ds ss fs vs start pre post l r w a B /\
  rg_missing fresh next = FILTER (\k. k <> j) (rg_missing fresh ds) /\
  (!k. k <> j ==>
    rg_run 2 k old fresh next ss fs vs start pre post l r w a B =
    rg_run 2 k old fresh ds ss fs vs start pre post l r w a B)
Proof
  simp[rg_copy_candidate] >> strip_tac >> gvs[] >>
  `rg_shape old fresh ((j,row)::ds) ss` by metis_tac[rg_supply_hole] >>
  `MEM j fresh` by metis_tac[rg_missing_mem] >>
  `rg_run 2 j old fresh ((j,row)::ds) ss fs vs start pre post l r w a B =
   rg_resume fs vs start pre post l r w a B row` by
    (irule rg_fresh_local >> simp[ALOOKUP_def,rgc_selected]) >>
  simp[rg_missing_insert] >> metis_tac[rg_old_preserved,rg_run_other_hole]
QED

(* A local anchor is complete for planning. Even an arbitrarily different
   external program could be accepted here only if this exact old program
   is already an admissible repair. This concerns acceptance at the cut;
   resumption can still reject revoked evidence. *)
Theorem rg_copy_complete:
  rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\
  MEM j (rg_missing fresh ds) /\ MEM (i,j) ss /\ ALOOKUP old i = SOME row ==>
  ((?donor. rg_partial (rg_run 0 q old fresh ((j,donor)::ds) ss
                          fs vs start pre post l r w a B)) <=>
   rg_partial (rg_run 0 q old fresh ((j,row)::ds) ss fs vs start pre post l r w a B))
Proof
  strip_tac >> simp[rg_copy_admission] >> eq_tac
  >- (strip_tac >>
      `rg_seam_ok fs vs l B row donor` by metis_tac[rg_incident_fits_def,SOME_11] >>
      `rg_body_ok fs vs l B (SND row)` by fs[rg_seam_ok_def] >>
      fs[rg_incident_fits_def] >> metis_tac[rg_seam_trans,rg_seam_sym]) >>
  metis_tac[]
QED
