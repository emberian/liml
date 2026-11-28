Theory observationJointDisclosureSearch
Ancestors observationJointDisclosure dependentCoordinateStrategy list rich_list option arithmetic

(* Keep every physical source that the new target still cannot serve. *)
Definition ojh_rest_def:
  ojh_rest good src j = FILTER (λi. ~good i j) src
End

Triviality ojh_cover_none:
  ojg_cover src dst good [] <=> src = []
Proof Cases_on `src` >> simp[ojg_cover_def] >> metis_tac[]
QED

Triviality ojh_cover_one:
  ojg_cover src dst good (j::batch) <=>
    MEM j dst /\ ojg_cover (ojh_rest good src j) dst good batch
Proof simp[ojg_cover_def,ojh_rest_def,EVERY_MEM,EXISTS_MEM,MEM_FILTER] >> metis_tac[]
QED

Triviality ojh_zero:
  ojg_budget 0 src dst good <=> src = []
Proof simp[ojg_information_budget,ojh_cover_none]
QED

Triviality ojh_step:
  ojg_budget (SUC n) src dst good <=>
  src = [] \/ ?j. MEM j dst /\ ojg_budget n (ojh_rest good src j) dst good
Proof
  pure_rewrite_tac[ojg_information_budget] >> eq_tac >> strip_tac
  >- (Cases_on `batch` >> fs[ojh_cover_none,ojh_cover_one] >> metis_tac[])
  >- (qexists_tac `[]` >> simp[ojh_cover_none]) >>
  qexists_tac `j::batch` >> simp[ojh_cover_one]
QED

(* Search in receiving order with a width budget. The source list shrinks
   whenever a chosen row covers an additional origin; finite fuel also
   handles a catalog containing useless or duplicate receiving rows. *)
Definition ojh_find_def:
  ojh_find 0 src dst good = (if src = [] then SOME [] else NONE) /\
  ojh_find (SUC n) src dst good =
    (if src = [] then SOME [] else dcs_first (λj.
       OPTION_MAP (CONS j) (ojh_find n (ojh_rest good src j) dst good)) dst)
End

Theorem ojh_decides:
  !n src. ojh_find n src dst good <> NONE <=> ojg_budget n src dst good
Proof
  Induct >> simp[ojh_find_def,ojh_zero,ojh_step,dcs_first_possible] >>
  gen_tac >> Cases_on `src = []` >> simp[] >>
  `!v f. OPTION_MAP f v <> NONE <=> v <> NONE` by (Cases >> simp[]) >>
  pure_rewrite_tac[dcs_first_possible] >> simp[]
QED

Theorem ojh_returns_cover:
  !n src batch. ojh_find n src dst good = SOME batch ==>
    LENGTH batch <= n /\ ojg_cover src dst good batch
Proof
  Induct >> simp[ojh_find_def] >> rpt gen_tac >> Cases_on `src = []` >> simp[ojh_cover_none] >>
  strip_tac >> drule dcs_first_some >> strip_tac >>
  fs[OPTION_MAP_EQ_SOME] >> gvs[ojh_cover_one] >> metis_tac[]
QED

(* The number of catalog entries always suffices when
   each source has at least one individually admissible landing. *)
Theorem ojh_full_catalog:
  (!i. MEM i src ==> ?j. MEM j dst /\ good i j) <=>
  ojh_find (LENGTH dst) src dst good <> NONE
Proof
  simp[ojh_decides,ojg_information_budget] >> eq_tac >> strip_tac
  >- (qexists_tac `dst` >> simp[ojg_cover_def,EVERY_MEM,EXISTS_MEM]) >>
  fs[ojg_cover_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem ojh_two_outcomes:
  ojh_find 1 ojg_three ojg_three ($<>) = NONE /\
  ojh_find 2 ojg_three ojg_three ($<>) = SOME [0;1]
Proof EVAL_TAC
QED
