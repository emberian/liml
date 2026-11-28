Theory sectionInterfaceSparse
Ancestors sorting alist relation arithmetic list option pair pred_set

Definition sis_sort_def:
  sis_sort xs = QSORT (λx y:num # num. FST x <= FST y) xs
End

Theorem sis_keys:
  ALL_DISTINCT (MAP FST (sis_sort xs)) <=> ALL_DISTINCT (MAP FST xs)
Proof
  simp[sis_sort_def] >> metis_tac[QSORT_PERM,PERM_MAP,ALL_DISTINCT_PERM,PERM_SYM]
QED

Theorem sis_lookup:
  ALL_DISTINCT (MAP FST xs) ==> ALOOKUP (sis_sort xs) i = ALOOKUP xs i
Proof
  strip_tac >>
  `ALOOKUP xs = ALOOKUP (sis_sort xs)` by
    (irule ALOOKUP_ALL_DISTINCT_PERM_same >> simp[sis_sort_def] >>
     metis_tac[QSORT_PERM,PERM_MAP,PERM_LIST_TO_SET]) >> simp[]
QED

Theorem sis_order:
  SORTED $<= (MAP FST (sis_sort xs))
Proof
  simp[sorted_map,sis_sort_def,inv_image_def] >> irule QSORT_SORTED >>
  simp[transitive_def,total_def] >> decide_tac
QED

Triviality sis_reassemble:
  !xs f. (!k v. MEM (k,v) xs ==> f k = SOME v) ==>
    MAP (λk. (k,THE (f k))) (MAP FST xs) = xs
Proof
  Induct >- simp[] >> Cases >> simp[] >> metis_tac[THE_DEF]
QED

Triviality sis_key_ext:
  !ks ls:num list. SORTED $<= ks /\ SORTED $<= ls /\
      ALL_DISTINCT ks /\ ALL_DISTINCT ls /\ set ks = set ls ==> ks = ls
Proof
  `transitive (($<=):num -> num -> bool) /\ antisymmetric (($<=):num -> num -> bool)` by
    (simp[transitive_def,antisymmetric_def] >> decide_tac) >>
  metis_tac[SORTED_ALL_DISTINCT_LIST_TO_SET_EQ]
QED

Theorem sis_sort_exact:
  ALL_DISTINCT (MAP FST xs) /\ ALL_DISTINCT (MAP FST ys) ==>
  (sis_sort xs = sis_sort ys <=> !i. ALOOKUP xs i = ALOOKUP ys i)
Proof
  strip_tac >> eq_tac >- metis_tac[sis_lookup] >> strip_tac >>
  `MAP FST (sis_sort xs) = MAP FST (sis_sort ys)` by
    (irule sis_key_ext >> simp[sis_keys,sis_order,EXTENSION] >>
     metis_tac[ALOOKUP_NONE,sis_lookup]) >>
  `!zs. ALL_DISTINCT (MAP FST zs) ==>
     MAP (λk. (k,THE (ALOOKUP zs k))) (MAP FST (sis_sort zs)) = sis_sort zs`
    by (rpt strip_tac >> irule sis_reassemble >>
        metis_tac[sis_lookup,sis_keys,ALOOKUP_ALL_DISTINCT_MEM]) >>
  `ALOOKUP xs = ALOOKUP ys` by simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem sis_sort_idem:
  ALL_DISTINCT (MAP FST xs) ==> sis_sort (sis_sort xs) = sis_sort xs
Proof metis_tac[sis_sort_exact,sis_keys,sis_lookup]
QED
