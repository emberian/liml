Theory dependentRepairSupport
Ancestors
  arithmetic list pred_set combin

(* A checker consumes a list of evidence statements. Extensionality and
   monotonicity are required only inside the finite inventory for this cut. *)
Definition drs_rep_def:
  drs_rep U test P <=> !xs. set xs SUBSET U ==> (test xs <=> P (set xs))
End

Definition drs_up_def:
  drs_up U P <=> !x y. x SUBSET y /\ y SUBSET U /\ P x ==> P y
End

Definition drs_min_def:
  drs_min U P x <=> x SUBSET U /\ P x /\ !y. y PSUBSET x ==> ~P y
End

Definition drs_block_def:
  drs_block U P d <=> ~P (U DIFF d)
End

Definition drs_hits_def:
  drs_hits family d <=> !s. s IN family ==> ~DISJOINT d s
End

(* Deletion tests inspect immediate neighbours of a candidate. Under a
   monotone policy these suffice even when many unrelated sets can repair it. *)
Theorem drs_min_local:
  drs_up U P ==>
   (drs_min U P x <=>
    x SUBSET U /\ P x /\ !a. a IN x ==> ~P (x DELETE a))
Proof
  strip_tac >> Cases_on `x SUBSET U` >> simp[drs_min_def] >>
  Cases_on `P x` >> simp[] >> eq_tac >> strip_tac >> rpt strip_tac
  >- (`x DELETE a PSUBSET x` by (simp[PSUBSET_MEMBER,DELETE_SUBSET] >> qexists_tac `a` >> simp[]) >> metis_tac[]) >>
  `?a. a IN x /\ a NOTIN y` by metis_tac[PSUBSET_MEMBER] >>
  `y SUBSET x DELETE a /\ x DELETE a SUBSET U` by (fs[PSUBSET_DEF,SUBSET_DEF] >> metis_tac[IN_DELETE]) >>
  metis_tac[drs_up_def]
QED

(* Every admitted finite set contains a globally minimal admitted subset.
   The extraction lemma itself does not need monotonicity. *)
Theorem drs_extract:
  !n x. FINITE x /\ CARD x = n /\ P x /\ x SUBSET U ==>
    ?m. drs_min U P m /\ m SUBSET x
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `!y. y PSUBSET x ==> ~P y`
  >- (qexists_tac `x` >> simp[drs_min_def]) >>
  `?y. y PSUBSET x /\ P y` by metis_tac[] >>
  `FINITE y /\ CARD y < n /\ y SUBSET x /\ y SUBSET U`
    by metis_tac[PSUBSET_DEF,SUBSET_FINITE,CARD_PSUBSET,SUBSET_TRANS] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `CARD y` mp_tac) >>
  simp[] >> disch_then(qspec_then `y` mp_tac) >> simp[] >> metis_tac[SUBSET_TRANS]
QED

Theorem drs_generated:
  FINITE U /\ drs_up U P /\ x SUBSET U ==>
    (P x <=> ?m. drs_min U P m /\ m SUBSET x)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- metis_tac[drs_extract,SUBSET_FINITE] >>
  metis_tac[drs_min_def,drs_up_def]
QED

(* Minimal elements of a generated upward closure are precisely the minimal
   generators, even when the original generator family has redundancies. *)
Theorem drs_min_generators:
  (!s. B s ==> s SUBSET U) /\
  (!x. x SUBSET U ==> (P x <=> ?s. B s /\ s SUBSET x)) ==>
  (drs_min U P d <=> B d /\ !s. B s ==> ~(s PSUBSET d))
Proof
  strip_tac >>
  `!s. B s ==> P s` by metis_tac[SUBSET_REFL] >>
  simp[drs_min_def] >> eq_tac >> strip_tac
  >- ( `?s. B s /\ s SUBSET d` by metis_tac[] >>
       `s = d` by metis_tac[PSUBSET_DEF] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >>
  `y SUBSET U` by metis_tac[PSUBSET_DEF,SUBSET_TRANS] >>
  `?s. B s /\ s SUBSET y` by metis_tac[] >>
  metis_tac[SUBSET_PSUBSET_TRANS]
QED

(* Keeping kept makes a support attainable exactly when every missing element
   of that support is added. *)
Theorem drs_residual_generated:
  FINITE U /\ drs_up U P /\ kept SUBSET U /\ d SUBSET U DIFF kept ==>
  (P (kept UNION d) <=> ?m. drs_min U P m /\ m DIFF kept SUBSET d)
Proof
  strip_tac >>
  `kept UNION d SUBSET U` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  `!m. m SUBSET kept UNION d <=> m DIFF kept SUBSET d` by SET_TAC[] >>
  metis_tac[drs_generated]
QED

Theorem drs_residual_min:
  FINITE U /\ drs_up U P /\ kept SUBSET U ==>
  (drs_min (U DIFF kept) (λd. P (kept UNION d)) d <=>
   (?m. drs_min U P m /\ d = m DIFF kept) /\
   !m. drs_min U P m ==> ~(m DIFF kept PSUBSET d))
Proof
  strip_tac >>
  qspecl_then [`λr. ?m. drs_min U P m /\ r = m DIFF kept`,
               `λr. P (kept UNION r)`,`U DIFF kept`,`d`] mp_tac
    (Q.GENL [`B`,`P`,`U`,`d`] drs_min_generators) >>
  simp[] >>
  impl_tac
  >- (conj_tac
      >- (rw[drs_min_def,SUBSET_DEF] >> fs[]) >>
      metis_tac[drs_residual_generated]) >>
  metis_tac[]
QED

Theorem drs_block_up:
  drs_up U P ==> drs_up U (drs_block U P)
Proof
  rw[drs_up_def,drs_block_def] >>
  `U DIFF y SUBSET U DIFF x /\ U DIFF x SUBSET U` by (fs[SUBSET_DEF] >> metis_tac[IN_DIFF]) >>
  metis_tac[]
QED

Theorem drs_block_twice:
  x SUBSET U ==> (drs_block U (drs_block U P) x <=> P x)
Proof
  simp[drs_block_def,DIFF_DIFF_SUBSET]
QED

Theorem drs_block_hits:
  FINITE U /\ drs_up U P ==>
    (drs_block U P d <=> drs_hits {m | drs_min U P m} d)
Proof
  strip_tac >>
  `U DIFF d SUBSET U` by (fs[SUBSET_DEF] >> metis_tac[IN_DIFF]) >>
  drule_all drs_generated >>
  simp[drs_block_def,drs_hits_def] >> strip_tac >>
  `!m. drs_min U P m ==> (m SUBSET U DIFF d <=> DISJOINT d m)`
    by (simp[drs_min_def,SUBSET_DEF,DISJOINT_DEF,EXTENSION] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem drs_antichain:
  drs_min U P x /\ drs_min U P y /\ x SUBSET y ==> x = y
Proof
  rw[drs_min_def] >> metis_tac[PSUBSET_DEF]
QED


Definition drs_subsets_def:
  drs_subsets [] = [[]] /\
  drs_subsets (x::xs) =
    let rest = drs_subsets xs in rest ++ MAP (CONS x) rest
End

Triviality drs_subsets_sets_cons:
  MAP set (drs_subsets (x::xs)) =
    MAP set (drs_subsets xs) ++ MAP ($INSERT x) (MAP set (drs_subsets xs))
Proof
  simp[drs_subsets_def,LET_THM,MAP_MAP_o,o_DEF]
QED

Theorem drs_subsets_exact:
  !xs. IMAGE set (set (drs_subsets xs)) = POW (set xs)
Proof
  Induct >- simp[drs_subsets_def,POW_EQNS] >>
  gen_tac >> simp[drs_subsets_def,LET_THM,LIST_TO_SET_MAP,IMAGE_UNION,POW_INSERT] >>
  first_x_assum (SUBST1_TAC o SYM) >> simp[GSYM IMAGE_COMPOSE,o_DEF,UNION_COMM]
QED

Theorem drs_subsets_length:
  !xs. LENGTH (drs_subsets xs) = 2 ** LENGTH xs
Proof
  Induct >> simp[drs_subsets_def,LET_THM,EXP]
QED

Triviality drs_sets_in_source:
  MEM s (MAP set (drs_subsets xs)) ==> s SUBSET set xs
Proof
  simp[LIST_TO_SET_MAP,drs_subsets_exact,IN_POW]
QED

Triviality drs_insert_injective:
  x NOTIN s /\ x NOTIN t /\ x INSERT s = x INSERT t ==> s = t
Proof
  rw[EXTENSION] >> metis_tac[EXTENSION,IN_INSERT]
QED

Theorem drs_subsets_distinct:
  !xs. ALL_DISTINCT xs ==> ALL_DISTINCT (MAP set (drs_subsets xs))
Proof
  Induct >- simp[drs_subsets_def] >>
  simp[drs_subsets_sets_cons,ALL_DISTINCT_APPEND] >>
  rpt strip_tac
  >- (irule ALL_DISTINCT_MAP_INJ >> simp[] >> rpt strip_tac >>
      irule drs_insert_injective >> qexists_tac `h` >>
      imp_res_tac drs_sets_in_source >> fs[SUBSET_DEF] >> metis_tac[]) >>
  `e SUBSET set xs` by metis_tac[drs_sets_in_source] >>
  qpat_x_assum `MEM e (MAP ($INSERT h) _)` (mp_tac o REWRITE_RULE [MEM_MAP]) >>
  strip_tac >> gvs[SUBSET_DEF] >> metis_tac[IN_INSERT]
QED

Definition drs_check_def:
  drs_check test xs <=>
    test xs /\ EVERY (λa. ~test (FILTER (λb. b <> a) xs)) xs
End

Definition drs_supports_def:
  drs_supports test inventory = FILTER (drs_check test) (drs_subsets (nub inventory))
End

Definition drs_blockers_def:
  drs_blockers test inventory =
    drs_supports (λdel. ~test (FILTER (λa. ~MEM a del) inventory)) inventory
End

Definition drs_repairs_def:
  drs_repairs test inventory kept =
    drs_supports (λdelta. test (kept ++ delta)) (FILTER (λa. ~MEM a kept) inventory)
End

Theorem drs_filter_delete:
  set (FILTER (λb. b <> a) xs) = set xs DELETE a
Proof
  simp[EXTENSION,MEM_FILTER] >> metis_tac[]
QED

Theorem drs_filter_diff:
  set (FILTER (λa. ~MEM a ys) xs) = set xs DIFF set ys
Proof
  simp[EXTENSION,MEM_FILTER] >> metis_tac[]
QED

Theorem drs_check_exact:
  drs_rep U test P /\ drs_up U P /\ set xs SUBSET U ==>
    (drs_check test xs <=> drs_min U P (set xs))
Proof
  strip_tac >>
  `!a. set (FILTER (λb. b <> a) xs) SUBSET U`
    by (simp[drs_filter_delete] >> metis_tac[DELETE_SUBSET,SUBSET_TRANS]) >>
  simp[drs_check_def,EVERY_MEM,drs_min_local] >>
  fs[drs_rep_def] >> metis_tac[drs_filter_delete]
QED

(* Public indexing view of the executable list. *)
Definition drs_bundles_def:
  drs_bundles rows = IMAGE set (set rows)
End

Triviality drs_candidates:
  (?xs. MEM xs (drs_subsets (nub inventory)) /\ x = set xs) <=> x SUBSET set inventory
Proof
  mp_tac (Q.SPEC `nub inventory` drs_subsets_exact) >>
  disch_then (mp_tac o Q.AP_TERM `λc. x IN c`) >>
  simp[IN_IMAGE,IN_POW] >> metis_tac[]
QED

Theorem drs_supports_exact:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P ==>
    (x IN drs_bundles (drs_supports test inventory) <=> drs_min (set inventory) P x)
Proof
  strip_tac >>
  `!xs. MEM xs (drs_subsets (nub inventory)) ==> set xs SUBSET set inventory`
    by metis_tac[drs_candidates] >>
  simp[drs_bundles_def,drs_supports_def,IN_IMAGE,MEM_FILTER] >>
  metis_tac[drs_check_exact,drs_candidates,drs_min_def]
QED

Theorem drs_blockers_exact:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P ==>
    (d IN drs_bundles (drs_blockers test inventory) <=>
     drs_min (set inventory) (drs_block (set inventory) P) d)
Proof
  strip_tac >> simp[drs_blockers_def] >> irule drs_supports_exact >>
  simp[drs_block_up,drs_rep_def,drs_block_def] >>
  rpt strip_tac >> fs[drs_rep_def] >>
  `set (FILTER (λa. ~MEM a del) inventory) SUBSET set inventory`
   by simp[drs_filter_diff] >>
  qpat_x_assum `!xs. _` (qspec_then `FILTER (λa. ~MEM a del) inventory` mp_tac) >>
  simp[drs_filter_diff]
QED

Theorem drs_semantic_bases:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P ==>
   drs_bundles (drs_supports test inventory) = {m | drs_min (set inventory) P m} /\
   drs_bundles (drs_blockers test inventory) =
     {d | drs_min (set inventory) (drs_block (set inventory) P) d}
Proof
  strip_tac >> simp[EXTENSION,drs_supports_exact,drs_blockers_exact]
QED

Theorem drs_min_cong:
  (!x. x SUBSET U ==> (P x <=> Q x)) ==>
  (drs_min U P x <=> drs_min U Q x)
Proof
  rw[drs_min_def] >> metis_tac[PSUBSET_DEF,SUBSET_TRANS]
QED

Theorem drs_transversal_duality:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P ==>
  (d IN drs_bundles (drs_blockers test inventory) <=>
   drs_min (set inventory) (drs_hits (drs_bundles (drs_supports test inventory))) d) /\
  (s IN drs_bundles (drs_supports test inventory) <=>
   drs_min (set inventory) (drs_hits (drs_bundles (drs_blockers test inventory))) s)
Proof
  strip_tac >>
  drule_all drs_semantic_bases >> strip_tac >> simp[] >>
  conj_tac >> irule drs_min_cong >> rpt strip_tac
  >- simp[GSYM drs_block_hits] >>
  `drs_up (set inventory) (drs_block (set inventory) P)` by simp[drs_block_up] >>
  simp[GSYM drs_block_hits,drs_block_twice]
QED

Theorem drs_remove_exact:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P /\ del SUBSET set inventory ==>
  (~P (set inventory DIFF del) <=>
   ?b. b IN drs_bundles (drs_blockers test inventory) /\ b SUBSET del)
Proof
  strip_tac >> drule_all drs_semantic_bases >> strip_tac >> simp[GSYM drs_block_def] >>
  irule drs_generated >> simp[drs_block_up]
QED

Theorem drs_add_exact:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P /\ got SUBSET set inventory ==>
  (P got <=> ?s. s IN drs_bundles (drs_supports test inventory) /\ s SUBSET got)
Proof
  strip_tac >> drule_all drs_semantic_bases >> strip_tac >> simp[] >> irule drs_generated >> simp[]
QED

Theorem drs_repairs_exact:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P /\ set kept SUBSET set inventory ==>
   (d IN drs_bundles (drs_repairs test inventory kept) <=>
    drs_min (set inventory DIFF set kept) (λx. P (set kept UNION x)) d)
Proof
  strip_tac >> rw[drs_repairs_def,GSYM drs_filter_diff] >>
  irule drs_supports_exact >>
  simp[drs_rep_def,drs_up_def,drs_filter_diff] >>
  conj_tac >> rpt strip_tac
  >- (`set kept UNION x SUBSET set kept UNION x' /\ set kept UNION x' SUBSET set inventory`
        by (fs[SUBSET_DEF] >> metis_tac[IN_DIFF,IN_UNION]) >>
      metis_tac[drs_up_def]) >>
  `set (kept ++ delta) SUBSET set inventory`
    by (fs[SUBSET_DEF] >> metis_tac[MEM_APPEND,IN_DIFF]) >>
  fs[drs_rep_def] >> metis_tac[LIST_TO_SET_APPEND]
QED

Theorem drs_repairs_from_supports:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P /\ set kept SUBSET set inventory ==>
   (d IN drs_bundles (drs_repairs test inventory kept) <=>
    (?m. m IN drs_bundles (drs_supports test inventory) /\ d = m DIFF set kept) /\
    !m. m IN drs_bundles (drs_supports test inventory) ==> ~(m DIFF set kept PSUBSET d))
Proof
  strip_tac >> drule_all drs_repairs_exact >> simp[] >>
  drule_all drs_semantic_bases >> strip_tac >>
  simp[drs_residual_min]
QED

Triviality drs_filter_distinct_map:
  !xs. ALL_DISTINCT (MAP f xs) ==> ALL_DISTINCT (MAP f (FILTER test xs))
Proof
  Induct >> simp[] >> rw[] >> fs[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Theorem drs_output_unique:
  ALL_DISTINCT (MAP set (drs_supports test inventory)) /\
  ALL_DISTINCT (MAP set (drs_blockers test inventory)) /\
  ALL_DISTINCT (MAP set (drs_repairs test inventory kept))
Proof
  simp[drs_supports_def,drs_blockers_def,drs_repairs_def,
       drs_filter_distinct_map,drs_subsets_distinct]
QED
