Theory endpointObservationGroups
Ancestors endpointCustody endpointObservation sorting list pred_set

(* Compare distinct occurrences in order, even when their log values agree. *)
Definition eog_pairwise_def:
  eog_pairwise R [] = T /\
  eog_pairwise R (x::xs) = (EVERY (R x) xs /\ eog_pairwise R xs)
End

Triviality eog_pairwise_append:
  !xs ys. eog_pairwise R (xs ++ ys) <=>
    eog_pairwise R xs /\ eog_pairwise R ys /\
    (!x y. MEM x xs /\ MEM y ys ==> R x y)
Proof Induct >> simp[eog_pairwise_def,EVERY_MEM] >> metis_tac[]
QED

Triviality eog_pairwise_reverse:
  !xs. eog_pairwise R (REVERSE xs) <=> eog_pairwise (λx y. R y x) xs
Proof Induct >> simp[eog_pairwise_def,eog_pairwise_append,EVERY_MEM] >> metis_tac[]
QED

Definition eog_before_def:
  eog_before x y <=> DISJOINT (eo_writes x) (eo_access y)
End

Triviality eog_flat_before:
  !gs. eog_before (FLAT gs) g <=> !x. MEM x gs ==> eog_before x g
Proof
  Induct >> fs[eog_before_def,eo_writes_append,DISJOINT_UNION] >> metis_tac[]
QED

(* The completed prefix is itself a transaction. If its original validation
   failed there is no state at which the final group could run. *)
Triviality eog_append_last:
  eo_run live delta g b = SOME r ==>
  ((?f. eo_run live delta (xs ++ g) b = SOME f) <=>
    (?l. eo_run live delta xs b = SOME l) /\ eog_before xs g)
Proof
  strip_tac >> Cases_on `eo_run live delta xs b`
  >- simp[eo_run_append]
  >> simp[eog_before_def] >> metis_tac[eo_serialization_exact]
QED

Theorem eog_schedule_exact:
  !gs. EVERY (λg. ?r. eo_run live delta g b = SOME r) gs ==>
    ((?final. eo_run live delta (FLAT gs) b = SOME final) <=> eog_pairwise eog_before gs)
Proof
  ho_match_mp_tac SNOC_INDUCT >> conj_tac >- simp[eog_pairwise_def,eo_run_def] >>
  simp[SNOC_APPEND,eog_pairwise_append,eog_pairwise_def] >>
  metis_tac[eog_flat_before,eog_append_last]
QED

Triviality eog_both_perm:
  !xs ys. PERM xs ys ==>
    (eog_pairwise (λx y. eog_before x y /\ eog_before y x) xs <=>
     eog_pairwise (λx y. eog_before x y /\ eog_before y x) ys)
Proof ho_match_mp_tac PERM_STRONG_IND >> simp[eog_pairwise_def,EVERY_MEM] >> metis_tac[PERM_MEM_EQ]
QED

Triviality eog_two_directions:
  eog_pairwise (λx y. eog_before x y /\ eog_before y x) gs <=>
  eog_pairwise eog_before gs /\ eog_pairwise eog_before (REVERSE gs)
Proof
  simp[eog_pairwise_reverse] >> Induct_on `gs` >> simp[eog_pairwise_def,EVERY_MEM] >> metis_tac[]
QED

(* The original order and its reverse test the two directions of every
   conflict. Joint success of these two orders suffices for all permutations. *)
Theorem eog_all_orders:
  EVERY (λg. ?r. eo_run live delta g b = SOME r) gs ==>
  ((!order. PERM gs order ==> ?f. eo_run live delta (FLAT order) b = SOME f) <=>
    eog_pairwise (λx y. eog_before x y /\ eog_before y x) gs)
Proof
  strip_tac >>
  `!order. PERM gs order ==> ((?f. eo_run live delta (FLAT order) b = SOME f) <=> eog_pairwise eog_before order)`
    by (rpt strip_tac >> irule eog_schedule_exact >> metis_tac[PERM_EVERY]) >>
  metis_tac[eog_two_directions,eog_both_perm,PERM_REFL,PERM_REVERSE]
QED

Theorem eog_forward_reverse_test:
  EVERY (λg. ?r. eo_run live delta g b = SOME r) gs ==>
  ((!order. PERM gs order ==> ?f. eo_run live delta (FLAT order) b = SOME f) <=>
   (?u. eo_run live delta (FLAT gs) b = SOME u) /\
   (?v. eo_run live delta (FLAT (REVERSE gs)) b = SOME v))
Proof
  strip_tac >>
  `EVERY (λg. ?r. eo_run live delta g b = SOME r) (REVERSE gs)` by
    metis_tac[PERM_EVERY,PERM_REVERSE] >>
  metis_tac[eog_two_directions,eog_all_orders,eog_schedule_exact]
QED

Theorem eog_atomic_schedule:
  EVERY (λg. ?r. eo_run live delta g b = SOME r) gs ==>
  (FST (eo_commit live delta (FLAT gs) b) <=> eog_pairwise eog_before gs) /\
  (~eog_pairwise eog_before gs ==> eo_commit live delta (FLAT gs) b = (F,b))
Proof
  strip_tac >> drule eog_schedule_exact >>
  Cases_on `eo_run live delta (FLAT gs) b` >> simp[eo_commit_def]
QED

Triviality eog_member_writes:
  !gs. k IN eo_writes (FLAT gs) <=> ?g. MEM g gs /\ k IN eo_writes g
Proof Induct >> simp[eo_writes_append] >> metis_tac[]
QED

Triviality eog_serial_end:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  eo_run live delta ys left = SOME out ==>
  DISJOINT (eo_writes xs) (eo_access ys) /\ out = ec_overlay (eo_access ys) right left
Proof
  strip_tac >>
  `DISJOINT (eo_writes xs) (eo_access ys)` by metis_tac[eo_serial_requires] >>
  drule_all eo_serial_overlay >> simp[]
QED

(* Derive a pointwise product of independent effects, directly from the
   actual successful serialization. A read-only group contributes no head. *)
Theorem eog_writer_value:
  !gs out g z k.
    EVERY (λh. ?v. eo_run live delta h b = SOME v) gs /\
    eo_run live delta (FLAT gs) b = SOME out /\ MEM g gs /\
    eo_run live delta g b = SOME z /\ k IN eo_writes g ==> out k = z k
Proof
  ho_match_mp_tac SNOC_INDUCT >> conj_tac >- simp[] >>
  qx_gen_tac `gs` >> strip_tac >> qx_gen_tac `last` >>
  simp[SNOC_APPEND,eo_run_append] >> rpt gen_tac >> strip_tac >>
  drule_all eog_serial_end >> strip_tac >>
  Cases_on `g = last`
  >- (gvs[] >> `k IN eo_access g` by metis_tac[eo_write_subset,SUBSET_DEF] >>
      simp[ec_overlay_def]) >>
  `k IN eo_writes (FLAT gs)` by (simp[eog_member_writes] >> metis_tac[]) >>
  `k NOTIN eo_access last` by metis_tac[IN_DISJOINT] >>
  simp[ec_overlay_def] >> metis_tac[]
QED

Theorem eog_successful_set_confluence:
  set gs = set hs /\ EVERY (λg. ?v. eo_run live delta g b = SOME v) gs /\
  eo_run live delta (FLAT gs) b = SOME out /\ eo_run live delta (FLAT hs) b = SOME other ==>
  out = other
Proof
  strip_tac >>
  `!g. MEM g gs <=> MEM g hs` by fs[EXTENSION] >>
  `EVERY (λg. ?v. eo_run live delta g b = SOME v) hs` by fs[EVERY_MEM] >>
  `eo_writes (FLAT gs) = eo_writes (FLAT hs)` by
    (rw[EXTENSION,eog_member_writes] >> metis_tac[]) >>
  rw[FUN_EQ_THM] >> Cases_on `x IN eo_writes (FLAT gs)`
  >- (fs[eog_member_writes] >>
      `MEM g hs` by metis_tac[] >>
      `?v. eo_run live delta g b = SOME v` by
        (qpat_x_assum `EVERY _ gs` mp_tac >> simp[EVERY_MEM]) >>
      `out x = v x` by metis_tac[Q.SPECL [`gs`,`out`,`g`,`v`,`x`] eog_writer_value] >>
      `other x = v x` by metis_tac[Q.SPECL [`hs`,`other`,`g`,`v`,`x`] eog_writer_value] >>
      simp[]) >>
  metis_tac[eo_untouched]
QED

Theorem eog_common_final:
  EVERY (λg. ?r. eo_run live delta g b = SOME r) gs ==>
  ((?final. !order. PERM gs order ==> eo_run live delta (FLAT order) b = SOME final) <=>
    eog_pairwise (λx y. eog_before x y /\ eog_before y x) gs)
Proof
  strip_tac >> drule eog_all_orders >> strip_tac >> eq_tac
  >- metis_tac[] >>
  strip_tac >>
  `?final. eo_run live delta (FLAT gs) b = SOME final` by metis_tac[PERM_REFL] >>
  qexists_tac `final` >> rpt strip_tac >>
  metis_tac[eog_successful_set_confluence,PERM_LIST_TO_SET]
QED
