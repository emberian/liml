Theory continuationDictionaryMerge
Ancestors continuationDictionary list rich_list option pred_set arithmetic

(* Independently allocated dense tables can agree on all old numbers in a
   common extension exactly when one already extends the other. *)
Theorem cdm_strict_merge:
  (?merged. xs <<= merged /\ ys <<= merged) <=> xs <<= ys \/ ys <<= xs
Proof metis_tac[prefixes_is_prefix_total,isPREFIX_REFL]
QED

Theorem cdm_conflicting_births:
  u <> v ==> ~?merged. xs ++ [u] <<= merged /\ xs ++ [v] <<= merged
Proof pure_rewrite_tac[cdm_strict_merge] >> simp[IS_PREFIX_APPENDS,isPREFIX]
QED

(* Re-address an actual continuation slot by the signature stored there.
   This is a partial map on all numbers, total on represented signatures. *)
Definition cdm_rekey_def:
  cdm_rekey src dst i =
    if i < LENGTH src then INDEX_OF (EL i src) dst else NONE
End

Theorem cdm_live:
  IS_SOME (cdm_rekey src dst i) <=> i < LENGTH src /\ MEM (EL i src) dst
Proof Cases_on `i < LENGTH src` >> simp[cdm_rekey_def] >>
  Cases_on `INDEX_OF (EL i src) dst` >> fs[INDEX_OF_eq_NONE,INDEX_OF_eq_SOME] >> metis_tac[MEM_EL]
QED

Theorem cdm_meaning:
  ALL_DISTINCT dst ==>
  (cdm_rekey src dst i = SOME j <=>
   i < LENGTH src /\ j < LENGTH dst /\ EL j dst = EL i src)
Proof
  strip_tac >> Cases_on `i < LENGTH src` >> simp[cdm_rekey_def] >>
  metis_tac[ALL_DISTINCT_INDEX_OF_EL,INDEX_OF_eq_SOME]
QED

Theorem cdm_total:
  (!i. i < LENGTH src ==> IS_SOME (cdm_rekey src dst i)) <=> set src SUBSET set dst
Proof simp[cdm_live,SUBSET_DEF] >> metis_tac[MEM_EL]
QED

Theorem cdm_injective:
  ALL_DISTINCT src /\ ALL_DISTINCT dst /\
  cdm_rekey src dst i = SOME k /\ cdm_rekey src dst j = SOME k ==> i = j
Proof
  strip_tac >> qpat_x_assum `ALL_DISTINCT dst` (fn h => fs[MATCH_MP cdm_meaning h]) >>
  metis_tac[ALL_DISTINCT_EL_IMP]
QED

(* Composition requires the middle table to represent the source. The
   final table may drop signatures; both routes then give the same NONE. *)
Theorem cdm_compose:
  set src SUBSET set middle ==>
  OPTION_BIND (cdm_rekey src middle i) (cdm_rekey middle dst) = cdm_rekey src dst i
Proof
  strip_tac >> Cases_on `i < LENGTH src` >> simp[cdm_rekey_def] >>
  `MEM (EL i src) middle` by (fs[SUBSET_DEF] >> metis_tac[MEM_EL]) >>
  Cases_on `INDEX_OF (EL i src) middle` >> fs[INDEX_OF_eq_NONE,INDEX_OF_eq_SOME,cdm_rekey_def]
QED

Theorem cdm_identity:
  ALL_DISTINCT src ==> cdm_rekey src src i = if i < LENGTH src then SOME i else NONE
Proof rw[cdm_rekey_def,ALL_DISTINCT_INDEX_OF_EL]
QED

Theorem cdm_join_support:
  set (cdd_extend xs ys) = set xs UNION set ys
Proof simp[EXTENSION,cdd_member]
QED

Theorem cdm_absorbs:
  !ys xs. set ys SUBSET set xs ==> cdd_extend xs ys = xs
Proof Induct >> simp[cdd_extend_def] >> rw[] >> fs[]
QED

Theorem cdm_join_idempotent:
  cdd_extend xs xs = xs
Proof simp[cdm_absorbs]
QED

(* Join gives priority to the left fork's assigned numbers. Association
   preserves them exactly when the encounter order of forks is fixed. *)
Theorem cdm_join_associative:
  !zs ys xs. cdd_extend xs (cdd_extend ys zs) = cdd_extend (cdd_extend xs ys) zs
Proof
  Induct >> simp[cdd_extend_def] >> rpt gen_tac >> Cases_on `MEM h ys` >>
  simp[cdd_member,GSYM cdd_compose,cdd_extend_def] >>
  Cases_on `MEM h xs` >> simp[cdd_member]
QED

Theorem cdm_join_left:
  ALL_DISTINCT xs /\ i < LENGTH xs ==> cdm_rekey xs (cdd_extend xs ys) i = SOME i
Proof
  strip_tac >> `ALL_DISTINCT (cdd_extend xs ys)` by simp[cdd_distinct] >>
  qspecl_then [`ys`,`xs`] strip_assume_tac cdd_prefix >>
  simp[cdm_rekey_def] >> metis_tac[ALL_DISTINCT_INDEX_OF_EL,EL_APPEND_EQN,LENGTH_APPEND,
                                   DECIDE ``i < n ==> i < n + k``]
QED

(* Inputs may come from different forks. Rebased IDs coincide precisely
   for equal continuation signatures. The lookup returns a live ID on both. *)
Theorem cdm_join_classes:
  ALL_DISTINCT xs /\ i < LENGTH xs /\ j < LENGTH ys ==>
  IS_SOME (cdm_rekey xs (cdd_extend xs ys) i) /\
  IS_SOME (cdm_rekey ys (cdd_extend xs ys) j) /\
  ((cdm_rekey xs (cdd_extend xs ys) i = cdm_rekey ys (cdd_extend xs ys) j) <=>
   EL i xs = EL j ys)
Proof
  strip_tac >>
  `MEM (EL i xs) xs /\ MEM (EL j ys) ys` by metis_tac[MEM_EL] >>
  `i < LENGTH (cdd_extend xs ys)` by
    (qspecl_then [`ys`,`xs`] strip_assume_tac cdd_prefix >> simp[]) >>
  `ALL_DISTINCT (cdd_extend xs ys)` by simp[cdd_distinct] >>
  simp[cdm_live,cdd_member,cdm_join_left,Once EQ_SYM_EQ,cdm_meaning,cdd_read_old]
QED

(* The two choices of preferred fork can order new signatures differently.
   Re-addressing between their complete unions and back is the identity. *)
Theorem cdm_join_roundtrip:
  ALL_DISTINCT xs /\ i < LENGTH (cdd_extend xs ys) ==>
  OPTION_BIND (cdm_rekey (cdd_extend xs ys) (cdd_extend ys xs) i)
    (cdm_rekey (cdd_extend ys xs) (cdd_extend xs ys)) = SOME i
Proof
  strip_tac >> `set (cdd_extend xs ys) SUBSET set (cdd_extend ys xs)`
    by simp[cdm_join_support,UNION_COMM] >>
  qpat_x_assum `_ SUBSET _` (fn h => pure_rewrite_tac[MATCH_MP cdm_compose h]) >>
  simp[cdm_identity,cdd_distinct]
QED
