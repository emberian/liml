Theory holeForecastPruningExact
Ancestors holeForecastPruning holeFutureUniform holeProtocol residentCalculus arithmetic list

Definition hfp_below_def:
  hfp_below (i:num) j <=>
    if j = 0 then i = 0 else i = j \/ hfp_below i (j DIV 2)
Termination
  WF_REL_TAC `measure SND` >> simp[DIV_LT_X] >> decide_tac
End

Triviality hfp_unfold:
  hfp_below i j <=> i = j \/ 0 < j /\ hfp_below i (j DIV 2)
Proof
  CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [hfp_below_def])) >> Cases_on `j = 0` >> simp[]
QED

Theorem hfp_root:
  hfp_below i i
Proof
  once_rewrite_tac[hfp_unfold] >> simp[]
QED

Theorem hfp_lower_bound:
  !j i. hfp_below i j ==> i <= j
Proof
  completeInduct_on `j` >> rw[] >>
  pop_assum (strip_assume_tac o ONCE_REWRITE_RULE [hfp_unfold]) >>
  gvs[] >>
  `j DIV 2 < j` by simp[DIV_LT_X] >>
  res_tac >> decide_tac
QED

Triviality hfp_children_parent:
  ((2 * i) DIV 2 = i) /\ ((2 * i + 1) DIV 2 = i)
Proof
  simp[ADD_DIV_ADD_DIV,MULT_COMM,MULT_DIV]
QED

Theorem hfp_step:
  !j i. hfp_below (2*i) j \/ hfp_below (2*i+1) j ==> hfp_below i j
Proof
  completeInduct_on `j` >> gen_tac >>
  once_rewrite_tac[hfp_unfold] >>
  strip_tac >> gvs[hfp_children_parent,hfp_root] >>
  TRY decide_tac >>
  `j DIV 2 < j` by simp[DIV_LT_X] >>
  metis_tac[]
QED

Theorem hfp_deeper:
  0 < i /\ (hfp_below (2*i) j \/ hfp_below (2*i+1) j) ==> j <> i
Proof
  strip_tac >> imp_res_tac hfp_lower_bound >> decide_tac
QED

Theorem hfp_disjoint:
  !j i. 0 < i ==> ~(hfp_below (2*i) j /\ hfp_below (2*i+1) j)
Proof
  completeInduct_on `j` >> gen_tac >> strip_tac >>
  once_rewrite_tac[hfp_unfold] >> strip_tac >>
  gvs[hfp_children_parent] >>
  TRY (imp_res_tac hfp_lower_bound >> decide_tac) >>
  `j DIV 2 < j` by simp[DIV_LT_X] >>
  metis_tac[]
QED

(* The full checker consults the supplied address word only below this
   node. The membership of the node itself is read by its parent. *)
Definition hfp_agree_def:
  hfp_agree i xs ys <=>
    !j. hfp_below i j /\ j <> i ==> (MEM j xs <=> MEM j ys)
End

Triviality hfp_agree_step:
  0 < i /\ hfp_agree i xs ys ==>
    (MEM (2*i) xs <=> MEM (2*i) ys) /\ (MEM (2*i+1) xs <=> MEM (2*i+1) ys) /\
    hfp_agree (2*i) xs ys /\ hfp_agree (2*i+1) xs ys
Proof
  simp[hfp_agree_def] >> metis_tac[hfp_root,hfp_step,hfp_deeper]
QED

Triviality hfp_tree_local:
  !t i pins guards. 0 < i /\ hfp_agree i xs ys ==>
    (hfu_tree base goal xs i pins guards t <=> hfu_tree base goal ys i pins guards t)
Proof
  Induct >- simp[hfu_tree_def] >> rpt gen_tac >> strip_tac >>
  drule_all hfp_agree_step >> strip_tac >>
  `0 < 2*i /\ 0 < 2*i+1` by decide_tac >>
  simp[hfu_tree_def] >> metis_tac[]
QED

Triviality hfp_choices_below:
  !t i pins guards. 0 < i ==> !j. MEM j (hfp_choices i pins guards t) ==>
    hfp_below i j /\ j <> i
Proof
  Induct >- simp[hfp_choices_def] >> rpt gen_tac >> strip_tac >>
  `0 < 2*i /\ 0 < 2*i+1` by decide_tac >>
  simp[hfp_choices_def] >> rw[] >> metis_tac[hfp_root,hfp_step,hfp_deeper]
QED

Triviality hfp_child_words:
  0 < i /\ ~(left /\ right) /\
  (!j. MEM j ls ==> hfp_below (2*i) j /\ j <> 2*i) /\
  (!j. MEM j rs ==> hfp_below (2*i+1) j /\ j <> 2*i+1) ==>
  let word = if right then 2*i+1 :: rs else if left then 2*i :: ls else ls ++ rs in
    (MEM (2*i) word <=> left) /\ (MEM (2*i+1) word <=> right) /\
    (~right ==> hfp_agree (2*i) word ls) /\ (~left ==> hfp_agree (2*i+1) word rs)
Proof
  rpt strip_tac >> `2*i <> 2*i+1` by decide_tac >>
  Cases_on `left` >> Cases_on `right` >> gvs[LET_THM,hfp_agree_def] >>
  metis_tac[hfp_disjoint,hfp_root]
QED

(* At a decidable comparison the checker may either explore its extra
   branch or omit it. When the comparison is open it must prove both. *)
Theorem hfp_choices_complete:
  !t i pins guards. 0 < i ==>
    (hfu_tree base goal (hfp_choices i pins guards t) i pins guards t <=>
     ?choices. hfu_tree base goal choices i pins guards t)
Proof
  Induct >- simp[hfu_tree_def] >> rpt gen_tac >> strip_tac >>
  eq_tac >- metis_tac[] >> strip_tac >>
  qabbrev_tac `left = (hfu_guard pins guards r0 r = SOME T)` >>
  qabbrev_tac `right = hfu_false pins guards r0 r` >>
  qabbrev_tac `p = hfu_learn pins r0 r` >>
  qabbrev_tac `ls = hfp_choices (2*i) p ((T,r0,r)::guards) t` >>
  qabbrev_tac `rs = hfp_choices (2*i+1) pins ((F,r0,r)::guards) t'` >>
  qabbrev_tac `word = if right then 2*i+1 :: rs else if left then 2*i :: ls else ls ++ rs` >>
  `0 < 2*i /\ 0 < 2*i+1` by decide_tac >>
  `~(left /\ right)` by (simp[Abbr `left`,Abbr `right`,hfu_false_def] >> rw[] >> gvs[]) >>
  `(MEM (2*i) word <=> left) /\ (MEM (2*i+1) word <=> right) /\
   (~right ==> hfp_agree (2*i) word ls) /\ (~left ==> hfp_agree (2*i+1) word rs)`
   by (qunabbrev_tac `word` >> irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM] hfp_child_words)) >>
       simp[Abbr `ls`,Abbr `rs`] >> metis_tac[hfp_choices_below]) >>
  `hfp_choices i pins guards (HPTest r0 r t t') = word` by
    simp[hfp_choices_def,Abbr `word`,Abbr `p`,Abbr `ls`,Abbr `rs`,Abbr `left`,Abbr `right`] >>
  `(~right ==> hfu_tree base goal choices (2*i) p ((T,r0,r)::guards) t) /\
   (~left ==> hfu_tree base goal choices (2*i+1) pins ((F,r0,r)::guards) t')`
    by (qpat_x_assum `hfu_tree _ _ choices _ _ _ _` mp_tac >>
        simp[Abbr `p`,Abbr `right`,Abbr `left`,hfu_tree_def] >> rw[] >> gvs[]) >>
  `(~right ==> hfu_tree base goal ls (2*i) p ((T,r0,r)::guards) t) /\
   (~left ==> hfu_tree base goal rs (2*i+1) pins ((F,r0,r)::guards) t')`
    by (qunabbrev_tac `ls` >> qunabbrev_tac `rs` >> metis_tac[]) >>
  `(~right ==> hfu_tree base goal word (2*i) p ((T,r0,r)::guards) t) /\
   (~left ==> hfu_tree base goal word (2*i+1) pins ((F,r0,r)::guards) t')`
    by metis_tac[hfp_tree_local] >>
  asm_rewrite_tac[hfu_tree_def] >>
  qunabbrev_tac `p` >> qunabbrev_tac `right` >> qunabbrev_tac `left` >>
  Cases_on `hfu_false pins guards r0 r` >>
  Cases_on `hfu_guard pins guards r0 r = SOME T` >> gvs[]
QED
