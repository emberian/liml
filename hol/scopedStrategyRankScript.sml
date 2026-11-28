Theory scopedStrategyRank
Ancestors scopedObserverPolicy sorting relation list pair option arithmetic

(* Score every origin at its original menu position. A fault invalidates the
   whole menu, while a disabled origin contributes no row to the ordering. *)
Definition ssr_score_def:
  ssr_score f xs i =
    OPTION_MAP (λ(enabled,p:num). if enabled then SOME (p,i,EL i xs) else NONE)
               (f (EL i xs))
End

Definition ssr_le_def:
  ssr_le desc (p:num,i:num,x) (q:num,j:num,y) <=>
    (if desc then q < p else p < q) \/ (p = q /\ i <= j)
End

Definition ssr_ranked_def:
  ssr_ranked desc f xs =
    OPTION_MAP (QSORT3 (ssr_le desc))
      (sop_collect (ssr_score f xs) (GENLIST I (LENGTH xs)))
End

Definition ssr_rank_def:
  ssr_rank desc f xs = OPTION_MAP (MAP (SND o SND)) (ssr_ranked desc f xs)
End

Triviality ssr_score_defined:
  IS_SOME (ssr_score f xs i) <=> IS_SOME (f (EL i xs))
Proof Cases_on `f (EL i xs)` >> simp[ssr_score_def]
QED

Triviality ssr_score_member:
  ssr_score f xs i = SOME (SOME (p,j,x)) <=>
  i = j /\ x = EL j xs /\ f x = SOME (T,p)
Proof
  Cases_on `i = j` >> Cases_on `x = EL j xs` >>
  Cases_on `f (EL i xs)` >> gvs[ssr_score_def] >>
  rename1 `f _ = SOME score` >> PairCases_on `score` >> Cases_on `score0` >> gvs[]
QED

Triviality ssr_total:
  total (ssr_le desc)
Proof Cases_on `desc` >> simp[total_def,FORALL_PROD,ssr_le_def] >> decide_tac
QED

Triviality ssr_transitive:
  transitive (ssr_le desc)
Proof Cases_on `desc` >> simp[transitive_def,FORALL_PROD,ssr_le_def] >> decide_tac
QED

Theorem ssr_defined:
  IS_SOME (ssr_ranked desc f xs) <=> EVERY (λx. IS_SOME (f x)) xs
Proof
  simp[ssr_ranked_def,IS_SOME_MAP,sop_collect_defined,EVERY_EL,EL_GENLIST,ssr_score_defined]
QED

Theorem ssr_rank_defined:
  IS_SOME (ssr_rank desc f xs) <=> EVERY (λx. IS_SOME (f x)) xs
Proof simp[ssr_rank_def,IS_SOME_MAP,ssr_defined]
QED

Theorem ssr_ranked_member:
  ssr_ranked desc f xs = SOME rows ==>
  (MEM (p,i,x) rows <=> i < LENGTH xs /\ x = EL i xs /\ f x = SOME (T,p))
Proof
  simp[ssr_ranked_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[QSORT3_MEM] >>
  imp_res_tac sop_collect_member >> simp[MEM_GENLIST,ssr_score_member]
QED

Theorem ssr_sorted:
  ssr_ranked desc f xs = SOME rows ==> SORTED (ssr_le desc) rows
Proof simp[ssr_ranked_def,OPTION_MAP_EQ_SOME] >> metis_tac[QSORT3_SORTED,ssr_total,ssr_transitive]
QED

Triviality ssr_indices:
  !is rows. ALL_DISTINCT is /\ sop_collect (ssr_score f xs) is = SOME rows ==>
    ALL_DISTINCT (MAP (FST o SND) rows)
Proof
  Induct >> simp[sop_collect_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `choice` >> gvs[] >> PairCases_on `x` >>
  gvs[ssr_score_member,MEM_MAP,EXISTS_PROD] >>
  imp_res_tac sop_collect_member >> gvs[ssr_score_member]
QED

Theorem ssr_unique_indices:
  ssr_ranked desc f xs = SOME rows ==> ALL_DISTINCT (MAP (FST o SND) rows)
Proof
  simp[ssr_ranked_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[] >>
  `ALL_DISTINCT (GENLIST I (LENGTH xs))` by simp[ALL_DISTINCT_GENLIST] >>
  drule_all ssr_indices >> metis_tac[PERM_QSORT3,PERM_MAP,ALL_DISTINCT_PERM]
QED

Triviality ssr_ord_el:
  ALL_DISTINCT (MAP key xs) /\ m < LENGTH xs /\ n < LENGTH xs ==>
    (key (EL m xs) = key (EL n xs) <=> m = n)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`MAP key xs`,`m`,`n`] ALL_DISTINCT_EL_IMP) >>
  simp[EL_MAP]
QED

Theorem ssr_order_forward:
  SORTED (ssr_le desc) xs /\ ALL_DISTINCT (MAP (FST o SND) xs) /\
  m < n /\ n < LENGTH xs /\ EL m xs = (p,i,x) /\ EL n xs = (q,j,y) ==>
    (if desc then q < p else p < q) \/ (p=q /\ i<j)
Proof
  strip_tac >>
  `ssr_le desc (p,i,x) (q,j,y)` by metis_tac[SORTED_EL_LESS,ssr_transitive] >>
  `m < LENGTH xs` by decide_tac >>
  drule_then (qspecl_then [`m`,`n`] mp_tac) ssr_ord_el >> simp[] >>
  Cases_on `desc` >> gvs[ssr_le_def] >> decide_tac
QED

Theorem ssr_order_exact:
  SORTED (ssr_le desc) xs /\ ALL_DISTINCT (MAP (FST o SND) xs) /\
  m < LENGTH xs /\ n < LENGTH xs /\ EL m xs = (p,i,x) /\ EL n xs = (q,j,y) ==>
    (m < n <=> (if desc then q < p else p < q) \/ (p=q /\ i<j))
Proof
  strip_tac >> Cases_on `m < n`
  >- (simp[] >> irule ssr_order_forward >>
      qexistsl_tac [`m`,`n`,`x`,`xs`,`y`] >> simp[]) >>
  Cases_on `m=n` >- (gvs[] >> Cases_on `desc` >> gvs[]) >>
  `n < m` by decide_tac >>
  mp_tac (Q.SPECL [`desc`,`xs`,`n`,`m`,`q`,`j`,`y`,`p`,`i`,`x`]
            (Q.GENL [`desc`,`xs`,`m`,`n`,`p`,`i`,`x`,`q`,`j`,`y`] ssr_order_forward)) >>
  Cases_on `desc` >> gvs[] >> decide_tac
QED

Theorem ssr_ranked_order:
  ssr_ranked desc f xs = SOME rows /\ m < LENGTH rows /\ n < LENGTH rows /\
  EL m rows = (p,i,x) /\ EL n rows = (q,j,y) ==>
    (m < n <=> (if desc then q < p else p < q) \/ (p=q /\ i<j))
Proof
  rpt strip_tac >>
  irule (Q.INST [`xs` |-> `rows`,`x` |-> `x`,`y` |-> `y`] ssr_order_exact) >>
  simp[] >> metis_tac[ssr_sorted,ssr_unique_indices]
QED

Theorem ssr_rank_member:
  ssr_rank desc f xs = SOME ys ==>
  (MEM x ys <=> MEM x xs /\ ?p. f x = SOME (T,p))
Proof
  simp[ssr_rank_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[MEM_MAP,EXISTS_PROD] >>
  imp_res_tac ssr_ranked_member >> simp[] >> metis_tac[MEM_EL]
QED

Triviality ssr_disabled:
  (?p. score = SOME (F,p:num)) <=> IS_SOME score /\ ~(?p. score = SOME(T,p))
Proof Cases_on `score` >> simp[] >> PairCases_on `x` >> Cases_on `x0` >> simp[]
QED

Triviality ssr_nil:
  (ys = [] <=> !x. ~MEM x ys)
Proof Cases_on `ys` >> simp[] >> metis_tac[]
QED

Theorem ssr_rank_empty:
  ssr_rank desc f xs = SOME [] <=> EVERY (λx. ?p. f x = SOME (F,p)) xs
Proof
  simp[ssr_disabled,EVERY_MEM] >>
  mp_tac (Q.INST [`desc` |-> `desc`,`f` |-> `f`,`xs` |-> `xs`] ssr_rank_defined) >>
  Cases_on `ssr_rank desc f xs` >> simp[EVERY_MEM] >> strip_tac
  >- metis_tac[] >>
  imp_res_tac ssr_rank_member >> simp[ssr_nil] >> metis_tac[]
QED

Triviality ssr_collect_outputs:
  !is rows. sop_collect (ssr_score f xs) is = SOME rows ==>
     MAP (SND o SND) rows =
       FILTER (λx. ?p. f x = SOME (T,p)) (MAP (λi. EL i xs) is)
Proof
  Induct >> simp[sop_collect_def] >> rpt gen_tac >>
  Cases_on `f (EL h xs)` >> simp[ssr_score_def] >>
  PairCases_on `x` >> Cases_on `x0` >> simp[] >>
  Cases_on `sop_collect (ssr_score f xs) is` >> simp[] >>
  strip_tac >> gvs[]
QED

Theorem ssr_rank_permutation:
  ssr_rank desc f xs = SOME ys ==>
  PERM (FILTER (λx. ?p. f x = SOME (T,p)) xs) ys
Proof
  simp[ssr_rank_def,ssr_ranked_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[] >>
  `GENLIST (λi. EL i xs) (LENGTH xs) = xs` by (irule GENLIST_EL >> simp[]) >>
  drule ssr_collect_outputs >> simp[MAP_GENLIST] >>
  metis_tac[PERM_MAP,PERM_QSORT3]
QED
