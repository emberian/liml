Theory endpointObservationGroups
Ancestors endpointObservation sorting list pred_set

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
