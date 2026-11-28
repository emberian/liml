Theory dependentRepairPolicy
Ancestors
  dependentRepairAtlasWitness dependentRepairAtlas dependentRepairSupport dependentRepairComposition list pair pred_set

(* base is already committed and U is the entire inventory considered at the
   receiving cut. A policy mandates a further set R, refuses a set D, and
   permits the vat to decide independently about every other fact. *)
Definition drb_policy_def:
  drb_policy U base P bad R D <=>
    base SUBSET U /\ R SUBSET U DIFF base /\ D SUBSET U DIFF base /\ DISJOINT R D /\
    !at. base UNION R SUBSET at /\ at SUBSET U DIFF D ==> P at /\ ~bad at
End

Triviality drb_between:
  base SUBSET U /\ R SUBSET U DIFF base /\ D SUBSET U DIFF base /\ DISJOINT R D ==>
  base UNION R SUBSET U DIFF D
Proof SET_TAC[]
QED

Triviality drb_subset_ambient:
  at SUBSET U DIFF D ==> at SUBSET U /\ U DIFF D SUBSET U
Proof SET_TAC[]
QED

Theorem drb_corners:
  drs_up U P /\ drs_up U bad ==>
  (drb_policy U base P bad R D <=>
   base SUBSET U /\ R SUBSET U DIFF base /\ D SUBSET U DIFF base /\
   DISJOINT R D /\ P (base UNION R) /\ ~bad (U DIFF D))
Proof
  strip_tac >> rewrite_tac[drb_policy_def] >>
  Cases_on `base SUBSET U /\ R SUBSET U DIFF base /\ D SUBSET U DIFF base /\ DISJOINT R D`
  >- (gvs[] >> `base UNION R SUBSET U DIFF D` by (irule drb_between >> simp[]) >>
      eq_tac >> strip_tac
      >- (qpat_x_assum `!at. _` (fn th => mp_tac (Q.SPEC `base UNION R` th) >>
          mp_tac (Q.SPEC `U DIFF D` th)) >> fs[]) >>
      gen_tac >> strip_tac >>
      `at SUBSET U /\ U DIFF D SUBSET U` by metis_tac[drb_subset_ambient] >>
      conj_tac >- (qpat_x_assum `drs_up U P` (mp_tac o REWRITE_RULE [drs_up_def]) >>
        disch_then (qspecl_then [`base UNION R`,`at`] mp_tac) >> simp[]) >>
      qpat_x_assum `drs_up U bad` (mp_tac o REWRITE_RULE [drs_up_def]) >>
      disch_then (qspecl_then [`at`,`U DIFF D`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

(* Maximal freedom means that neither a mandatory fact nor a withheld fact
   can be released back to optional status, even together. *)
Definition drb_min_def:
  drb_min U base P bad R D <=> drb_policy U base P bad R D /\
    !a b. a SUBSET R /\ b SUBSET D /\ drb_policy U base P bad a b ==> a = R /\ b = D
End

Triviality drb_shrink:
  drs_min U P x <=> x SUBSET U /\ P x /\ !a. a SUBSET x /\ P a ==> a = x
Proof simp[drs_min_def,PSUBSET_DEF] >> metis_tac[]
QED

Theorem drb_pareto:
  base SUBSET U /\ drs_up U P /\ drs_up U bad ==>
  (drb_min U base P bad R D <=>
   drs_min (U DIFF base) (λr. P (base UNION r)) R /\
   drs_min U (drs_block U bad) D /\ D SUBSET U DIFF base /\ DISJOINT R D)
Proof
  strip_tac >> simp[drb_min_def,drb_corners,drb_shrink,drs_block_def] >> eq_tac
  >- (rpt strip_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qpat_x_assum `!a b. _` (qspecl_then [`r`,`D`] mp_tac) >>
          metis_tac[SUBSET_REFL,SUBSET_TRANS,DISJOINT_SUBSET'])
      >- metis_tac[DIFF_SUBSET,SUBSET_TRANS] >>
      qpat_x_assum `!a b. _` (qspecl_then [`R`,`a`] mp_tac) >>
      metis_tac[SUBSET_REFL,SUBSET_TRANS,DISJOINT_SUBSET]) >>
  metis_tac[]
QED

Definition drb_plans_def:
  drb_plans inventory kept req atlas pins =
    let plus = drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept;
        cuts = drs_blockers (λfs. drp_check (dra_edges (dra_replay fs) atlas) pins <> NONE) inventory
    in FLAT (MAP (λr. MAP (λd. (r,d))
      (FILTER (λd. EVERY (λf. ~MEM f kept /\ ~MEM f r) d) cuts)) plus)
End

Theorem drb_plans_mem:
  MEM (r,d) (drb_plans inventory kept req atlas pins) <=>
    MEM r (drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept) /\
    MEM d (drs_blockers (λfs. drp_check (dra_edges (dra_replay fs) atlas) pins <> NONE) inventory) /\
    DISJOINT (set d) (set kept) /\ DISJOINT (set r) (set d)
Proof
  simp[drb_plans_def,LET_THM,MEM_FLAT,MEM_MAP,MEM_FILTER,EVERY_MEM,DISJOINT_ALT] >>
  eq_tac >> rpt strip_tac >> gvs[MEM_MAP,MEM_FILTER,EVERY_MEM] >> TRY (metis_tac[]) >>
  qexists_tac `MAP (λd. (r,d)) (FILTER (λd. EVERY (λf. ~MEM f kept /\ ~MEM f r) d)
    (drs_blockers (λfs. drp_check (dra_edges (dra_replay fs) atlas) pins <> NONE) inventory))` >>
  simp[MEM_MAP,MEM_FILTER,EVERY_MEM] >> metis_tac[]
QED

Theorem drb_projection:
  (?r d. MEM (r,d) (drb_plans inventory kept req atlas pins) /\ R = set r /\ D = set d) <=>
  R IN drs_bundles (drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept) /\
  D IN drs_bundles (drs_blockers (λfs. drp_check (dra_edges (dra_replay fs) atlas) pins <> NONE) inventory) /\
  DISJOINT D (set kept) /\ DISJOINT R D
Proof simp[drb_plans_mem,drs_bundles_def,IN_IMAGE] >> metis_tac[]
QED

(* This is a synthesis over donations and withholding at once. The least
   positive witnesses alone can be unsafe. No search over policies is
   needed after computing the two antichains and testing disjointness. *)
Theorem drb_synthesize:
  dra_wf req atlas /\ set kept SUBSET set inventory ==>
  ((?r d. MEM (r,d) (drb_plans inventory kept req atlas pins) /\ R = set r /\ D = set d) <=>
    drb_min (set inventory) (set kept) (dra_positive req) (dra_collision atlas pins) R D)
Proof
  strip_tac >> simp[drb_projection,drb_pareto,dra_positive_up,dra_collision_up] >>
  `R IN drs_bundles (drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept) <=>
   drs_min (set inventory DIFF set kept) (λr. dra_positive req (set kept UNION r)) R`
    by metis_tac[drs_repairs_exact,dra_native_rep,dra_positive_up] >>
  `D IN drs_bundles (drs_blockers (λfs. drp_check (dra_edges (dra_replay fs) atlas) pins <> NONE) inventory) <=>
   drs_min (set inventory) (drs_block (set inventory) (dra_collision atlas pins)) D`
    by metis_tac[drs_blockers_exact,dra_native_rep,dra_collision_up] >>
  `D SUBSET set inventory DIFF set kept <=> D SUBSET set inventory /\ DISJOINT D (set kept)`
    by SET_TAC[] >>
  metis_tac[drs_min_def]
QED

Theorem drb_worker_guarantee:
  dra_wf req atlas /\ set kept SUBSET set inventory /\
  MEM (r,d) (drb_plans inventory kept req atlas pins) /\
  set kept UNION set r SUBSET set fs /\ set fs SUBSET set inventory DIFF set d ==>
  dra_ready (dra_replay fs) req atlas pins
Proof
  strip_tac >>
  `drb_min (set inventory) (set kept) (dra_positive req) (dra_collision atlas pins) (set r) (set d)`
    by metis_tac[drb_synthesize] >>
  metis_tac[drb_min_def,drb_policy_def,dra_native_exact]
QED

(* Either inherited answer is deployable. The pair of boundary decisions
   records what must be present and what must stay outside this view. *)
Theorem drb_seam_policies:
  drb_plans [daw_common;daw_swap;daw_idle] [daw_common]
    [[daw_left;daw_right]] daw_atlas daw_anchors =
      [([daw_idle],[daw_swap]);([daw_swap],[daw_idle])]
Proof EVAL_TAC
QED
