Theory generativeDemandCutEquivalence
Ancestors generativeDemandEquivalence generativeDemandGrantSupport generativeDemandCut generativeDemand
          generativeDemandWire generativeDemandProgress dependentRepairSupport
          dependentCoordinateStrategy list pair pred_set option

(* Keep the inventory order. Removing irrelevant rows, duplicates and
   permutations gives one representative for each physical table. *)
Definition gdce_cuts_def:
  gdce_cuts = drs_subsets gd_complete_grants
End

Theorem gdce_cuts_size:
  LENGTH gdce_cuts = 64 /\ ALL_DISTINCT (MAP set gdce_cuts)
Proof
  simp[gdce_cuts_def,drs_subsets_length,gd_complete_grants_def] >>
  irule drs_subsets_distinct >> simp[]
QED

Triviality gdce_filter_subset:
  !xs. MEM (FILTER P xs) (drs_subsets xs)
Proof
  Induct >> simp[drs_subsets_def,LET_THM] >> gen_tac >>
  Cases_on `P h` >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem gdce_project_in_cuts:
  MEM (FILTER (λf. MEM f g) gd_complete_grants) gdce_cuts
Proof simp[gdce_cuts_def,gdce_filter_subset]
QED

(* Restoring the archived prefix and then applying the observer's future
   uses the same receiver grant table throughout both runs. *)
Theorem gdce_replay_project:
  gd_replay (FILTER (λf. MEM f g) gd_complete_grants)
    (gdw_run (FILTER (λf. MEM f g) gd_complete_grants) image) es =
  gd_replay g (gdw_run g image) es
Proof
  PairCases_on `image` >> simp[gdw_run_def] >>
  Cases_on `gd_get_tree image3` >> simp[GSYM gd_replay_append] >>
  simp[gd_replay_project_grants]
QED

(* Compute the selected history once per image. Its recorded read grants
   suffice to restore the exact state at each of the 64 receiver tables. *)
Definition gdce_prepare_def:
  gdce_prepare (home,rows,prefix,code) =
    case gd_get_tree code of
      NONE => (GDBad,[])
    | SOME tree => gd_transcript (gd_start rows home tree) prefix
End

Definition gdce_restore_def:
  gdce_restore g (s,ds) = if EVERY (λf. MEM f g) ds then s else GDRevoked
End

Theorem gdce_restore_exact:
  gdce_restore g (gdce_prepare image) = gdw_run g image
Proof
  PairCases_on `image` >> simp[gdce_prepare_def,gdw_run_def] >>
  Cases_on `gd_get_tree image3` >> simp[gdce_restore_def,gd_replay_transcript] >>
  Cases_on `gd_transcript (gd_start image1 image0 x) image2` >> simp[gdce_restore_def]
QED

Definition gdce_at_def:
  gdce_at l r g =
    OPTION_MAP ($, g) (gde_distinguish g (gdce_restore g l) (gdce_restore g r))
End

Definition gdce_all_def:
  gdce_all left right =
    dcs_first (gdce_at (gdce_prepare left) (gdce_prepare right)) gdce_cuts
End

Triviality gdce_first_none:
  dcs_first f xs = NONE <=> !x. MEM x xs ==> f x = NONE
Proof metis_tac[dcs_first_possible]
QED

Theorem gdce_at_none:
  gdce_at (gdce_prepare left) (gdce_prepare right) g = NONE <=>
  !es. gd_observe (gd_replay g (gdw_run g left) es) =
       gd_observe (gd_replay g (gdw_run g right) es)
Proof simp[gdce_at_def,gdce_restore_exact,gde_distinguish_none]
QED

Theorem gdce_all_none:
  gdce_all left right = NONE <=>
  !g es. gd_observe (gd_replay g (gdw_run g left) es) =
         gd_observe (gd_replay g (gdw_run g right) es)
Proof
  simp[gdce_all_def,gdce_first_none,gdce_at_none] >>
  eq_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `FILTER (λf. MEM f g) gd_complete_grants` mp_tac) >>
      simp[gdce_project_in_cuts,gdce_replay_project]) >>
  simp[]
QED

Theorem gdce_all_witness:
  gdce_all left right = SOME (g,es) ==>
  MEM g gdce_cuts /\
  gde_distinguish g (gdw_run g left) (gdw_run g right) = SOME es
Proof
  simp[gdce_all_def] >> strip_tac >> drule dcs_first_some >>
  simp[gdce_at_def,gdce_restore_exact,OPTION_MAP_EQ_SOME,PULL_EXISTS] >> metis_tac[]
QED

Theorem gdce_all_some:
  gdce_all left right = SOME (g,es) ==>
  MEM g gdce_cuts /\
  gd_observe (gd_replay g (gdw_run g left) es) <>
  gd_observe (gd_replay g (gdw_run g right) es)
Proof metis_tac[gdce_all_witness,gde_distinguish_sound]
QED

Theorem gdce_shortest_at_witness:
  gdce_all left right = SOME (g,es) /\
  gd_observe (gd_replay g (gdw_run g left) v) <>
  gd_observe (gd_replay g (gdw_run g right) v) ==> LENGTH es <= LENGTH v
Proof metis_tac[gdce_all_witness,gde_distinguish_shortest]
QED

(* Two archived branches have completed with the very same Unit result.
   The receiving cut can still tell them apart before any future event:
   the two histories read different Bool warrants. *)
Theorem gdce_archived_warrant_witness:
  let code = gd_put_tree (GDDemand 3 2 (GDInspect 4 0 (GDFinish 2 1) (GDFinish 2 1))) in
  let archive = λw. (0,gd_example_rows,[(0,0,w);(1,0,0)],code) in
    gdw_run gd_complete_grants (archive 0) = GDDone 0 1 0 /\
    gdw_run gd_complete_grants (archive 1) = GDDone 0 1 0 /\
    gdce_all (archive 0) (archive 1) = SOME ([(0,0,1)],[])
Proof EVAL_TAC
QED
