Theory dependentCoordinateObservability
Ancestors
  dependentCoordinateFiber dependentCoordinateProgram alist list rich_list pair option

(* A numeric reply is positive evidence. An undefined coordinate cannot be
   reported as a number. Capture all the defined readings in the given order. *)
Definition dco_capture_def:
  dco_capture (read:num -> num option) [] = [] /\
  dco_capture read (n::ns) =
    case read n of NONE => dco_capture read ns | SOME v => (n,v)::dco_capture read ns
End

Theorem dco_capture_mem:
  !names. MEM (n,v) (dco_capture read names) <=> MEM n names /\ read n = SOME v
Proof
  Induct >> simp[dco_capture_def] >> gen_tac >> Cases_on `read h` >>
  simp[] >> Cases_on `n = h` >> gvs[] >> metis_tac[]
QED

Theorem dco_capture_names:
  !names. MAP FST (dco_capture read names) = FILTER (\n. IS_SOME (read n)) names
Proof Induct >> simp[dco_capture_def] >> gen_tac >> Cases_on `read h` >> simp[]
QED

Theorem dco_truthful_capture:
  !qs. EVERY (\q. read (FST q) = SOME (SND q)) qs ==>
       dco_capture read (MAP FST qs) = qs
Proof Induct >> simp[dco_capture_def] >> gen_tac >> Cases_on `h` >> simp[]
QED

(* A target x can distinguish a rival y at n precisely when x can send a
   numeric reply and that reply would exclude y. This relation is directed. *)
Definition dco_separates_def:
  dco_separates ctx channels x y n <=>
    ?v. dc_read ctx x channels n = SOME v /\ dc_read ctx y channels n <> SOME v
End

Definition dco_extends_def:
  dco_extends ctx channels x y <=>
    !n v. dc_read ctx x channels n = SOME v ==> dc_read ctx y channels n = SOME v
End

Theorem dco_extension_order:
  dco_extends ctx channels x x /\
  (dco_extends ctx channels x y /\ dco_extends ctx channels y z ==> dco_extends ctx channels x z)
Proof simp[dco_extends_def] >> metis_tac[]
QED

Theorem dco_joint_fiber:
  MEM y (dc_candidates ctx domain channels (dco_capture (\n. dc_read ctx x channels n) names)) <=>
  MEM y domain /\ !n. MEM n names ==> ~dco_separates ctx channels x y n
Proof simp[dc_candidate_exact,dco_capture_mem,dco_separates_def] >> metis_tac[]
QED

Theorem dco_positive_is_named:
  dc_read ctx x channels n = SOME v ==> MEM n (MAP FST channels)
Proof
  Cases_on `ALOOKUP channels n` >> simp[dc_read_def] >> metis_tac[ALOOKUP_NONE,NOT_SOME_NONE]
QED

Theorem dco_full_profile:
  MEM y (dc_candidates ctx domain channels
           (dco_capture (\n. dc_read ctx x channels n) (MAP FST channels))) <=>
  MEM y domain /\ dco_extends ctx channels x y
Proof simp[dco_joint_fiber,dco_extends_def,dco_separates_def] >> metis_tac[dco_positive_is_named]
QED

(* All further truthful observations about x preserve y precisely when y
   extends x. Full optional signatures may still differ at an undefined x. *)
Theorem dco_indistinguishable_target:
  MEM x domain /\ MEM y domain ==>
  (dco_extends ctx channels x y <=>
   !qs. MEM x (dc_candidates ctx domain channels qs) ==> MEM y (dc_candidates ctx domain channels qs))
Proof
  strip_tac >> eq_tac
  >- (simp[dco_extends_def,dc_candidate_exact] >> metis_tac[]) >>
  strip_tac >> simp[dco_extends_def] >> rpt strip_tac >>
  qpat_x_assum `!qs. _` (qspec_then `[(n,v)]` mp_tac) >> simp[dc_candidate_exact]
QED

Theorem dco_joint_isolates:
  ALL_DISTINCT domain /\ MEM x domain ==>
  (dc_candidates ctx domain channels (dco_capture (\n. dc_read ctx x channels n) names) = [x] <=>
   !y. MEM y domain /\ y <> x ==> ?n. MEM n names /\ dco_separates ctx channels x y n)
Proof simp[dc_candidate_singleton,dco_joint_fiber,dco_separates_def] >> metis_tac[]
QED

(* For packets, at least one defined reading is required. Thus even a known
   singleton with a wholly undefined profile cannot issue a chart packet. *)
Triviality dco_capture_chart:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST channels) /\ ALL_DISTINCT names /\
  EVERY (\n. MEM n (MAP FST channels)) names /\ EVERY (\n. IS_SOME (read n)) names /\
  names <> [] ==>
  dc_chart_ok domain channels (dco_capture read names) /\ MAP FST (dco_capture read names) = names
Proof
  strip_tac >> `MAP FST (dco_capture read names) = names` by simp[dco_capture_names,FILTER_EQ_ID] >>
  simp[dc_chart_ok_def,NULL_EQ,EVERY_MEM,FORALL_PROD,dco_capture_mem] >>
  fs[EVERY_MEM] >> metis_tac[MAP]
QED

(* The least number of numeric observations needed to isolate x is the
   minimum number of defined channel names covering all rival rows by a
   separating reading. The equivalence works for each budget without
   postulating the existence of a diagnostic. *)
Theorem dco_diagnostic_budget:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST channels) /\ MEM x domain ==>
  ((?qs. dc_chart_ok domain channels qs /\ dc_candidates ctx domain channels qs = [x] /\ LENGTH qs <= budget) <=>
   ?names. ALL_DISTINCT names /\ names <> [] /\ LENGTH names <= budget /\
     EVERY (\n. MEM n (MAP FST channels)) names /\ EVERY (\n. IS_SOME (dc_read ctx x channels n)) names /\
     !y. MEM y domain /\ y <> x ==> ?n. MEM n names /\ dco_separates ctx channels x y n)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qexists_tac `MAP FST qs` >>
      `MEM x (dc_candidates ctx domain channels qs)` by simp[] >>
      `EVERY (\q. dc_read ctx x channels (FST q) = SOME (SND q)) qs`
        by fs[dc_candidate_exact,EVERY_MEM,FORALL_PROD] >>
      `dco_capture (\n. dc_read ctx x channels n) (MAP FST qs) = qs` by metis_tac[dco_truthful_capture] >>
      `!y. MEM y domain /\ y <> x ==> ?n. MEM n (MAP FST qs) /\ dco_separates ctx channels x y n`
        by metis_tac[dco_joint_isolates] >>
      fs[dc_chart_ok_def,NULL_EQ,EVERY_MAP,EVERY_MEM,FORALL_PROD] >> metis_tac[IS_SOME_DEF]) >>
  qexists_tac `dco_capture (\n. dc_read ctx x channels n) names` >>
  `dc_chart_ok domain channels (dco_capture (\n. dc_read ctx x channels n) names) /\
   MAP FST (dco_capture (\n. dc_read ctx x channels n) names) = names` by metis_tac[dco_capture_chart] >>
  simp[dco_joint_isolates] >> metis_tac[LENGTH_MAP]
QED

Theorem dco_positive_identifiability:
  ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST channels) /\ MEM x domain ==>
  ((?qs. dc_chart_ok domain channels qs /\ dc_candidates ctx domain channels qs = [x]) <=>
   (?n v. dc_read ctx x channels n = SOME v) /\
   !y. MEM y domain /\ dco_extends ctx channels x y ==> y = x)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (`MEM x (dc_candidates ctx domain channels qs)` by simp[] >>
      `?n v. MEM (n,v) qs` by
         (fs[dc_chart_ok_def,NULL_EQ] >> Cases_on `qs` >> fs[EXISTS_PROD] >> metis_tac[PAIR]) >>
      metis_tac[dc_candidate_exact,dco_indistinguishable_target,MEM]) >>
  qexists_tac `dco_capture (\n. dc_read ctx x channels n) (MAP FST channels)` >> conj_tac
  >- (simp[dc_chart_ok_def,NULL_EQ,dco_capture_names,FILTER_ALL_DISTINCT,EVERY_MEM,FORALL_PROD,dco_capture_mem] >>
      `MEM n (MAP FST channels)` by metis_tac[dco_positive_is_named] >>
      `MEM (n,v) (dco_capture (\n. dc_read ctx x channels n) (MAP FST channels))` by simp[dco_capture_mem] >>
      metis_tac[MEM]) >>
  simp[dc_candidate_singleton,dco_full_profile,dco_extension_order]
QED
