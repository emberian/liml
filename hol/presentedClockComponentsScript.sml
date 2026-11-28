Theory presentedClockComponents
Ancestors list rich_list pair arithmetic relation

(* A label is the least occurrence in its component. Joining two components
   changes only the larger of their two labels. *)
Definition pcp_replace_def:
  pcp_replace (loser:num) winner z = if z = loser then winner else z
End

Definition pcp_join_def:
  pcp_join (a,b) (labels:num list) =
    if a < LENGTH labels /\ b < LENGTH labels then
      let u = EL a labels; v = EL b labels in
      MAP (pcp_replace (MAX u v) (MIN u v)) labels
    else labels
End

Definition pcp_components_def:
  pcp_components n es = FOLDL (λlabels edge. pcp_join edge labels) (GENLIST I n) es
End

Definition pcp_canonical_def:
  pcp_canonical (ls:num list) <=>
    !x. x < LENGTH ls ==> EL x ls <= x /\ EL (EL x ls) ls = EL x ls
End

Theorem pcp_join_length[simp]:
  LENGTH (pcp_join e ls) = LENGTH ls
Proof Cases_on `e` >> rw[pcp_join_def,LET_THM]
QED

Theorem pcp_components_step[simp]:
  pcp_components n [] = GENLIST I n /\
  pcp_components n (SNOC e es) = pcp_join e (pcp_components n es)
Proof simp[pcp_components_def,FOLDL_SNOC]
QED

Theorem pcp_components_length[simp]:
  !es. LENGTH (pcp_components n es) = n
Proof Induct_on `es` using SNOC_INDUCT >> simp[]
QED

Triviality pcp_join_equal:
  x < LENGTH ls /\ y < LENGTH ls /\ EL x ls = EL y ls ==>
  EL x (pcp_join e ls) = EL y (pcp_join e ls)
Proof Cases_on `e` >> rw[pcp_join_def,LET_THM,EL_MAP]
QED

Triviality pcp_join_edge:
  a < LENGTH ls /\ b < LENGTH ls ==>
  EL a (pcp_join (a,b) ls) = EL b (pcp_join (a,b) ls)
Proof rw[pcp_join_def,LET_THM,EL_MAP,pcp_replace_def,MAX_DEF,MIN_DEF] >> decide_tac
QED

Theorem pcp_components_edge:
  !es. MEM (a,b) es /\ a < n /\ b < n ==>
       EL a (pcp_components n es) = EL b (pcp_components n es)
Proof
  Induct_on `es` using SNOC_INDUCT >> simp[] >> rpt strip_tac >>
  gvs[MEM_SNOC] >> metis_tac[pcp_components_length,pcp_join_edge,pcp_join_equal]
QED

Triviality pcp_canonical_replace:
  pcp_canonical ls /\ winner <= loser /\ winner < LENGTH ls /\ EL winner ls = winner ==>
  pcp_canonical (MAP (pcp_replace loser winner) ls)
Proof
  rw[pcp_canonical_def] >> `EL x ls <= x /\ EL (EL x ls) ls = EL x ls` by metis_tac[] >>
  `EL x ls < LENGTH ls` by decide_tac >>
  Cases_on `EL x ls = loser` >> simp[EL_MAP,pcp_replace_def] >> decide_tac
QED

Theorem pcp_join_canonical:
  pcp_canonical ls ==> pcp_canonical (pcp_join e ls)
Proof
  Cases_on `e` >> simp[pcp_join_def,LET_THM] >> rw[] >>
  irule pcp_canonical_replace >> fs[pcp_canonical_def,MIN_DEF,MAX_DEF] >>
  rw[] >> res_tac >> simp[] >> decide_tac
QED

Theorem pcp_components_labels:
  !es. pcp_canonical (pcp_components n es)
Proof
  Induct_on `es` using SNOC_INDUCT >> simp[pcp_join_canonical] >>
  simp[pcp_canonical_def,EL_GENLIST]
QED

Theorem pcp_components_canonical:
  x < n ==> EL x (pcp_components n es) <= x /\
    EL (EL x (pcp_components n es)) (pcp_components n es) = EL x (pcp_components n es)
Proof metis_tac[pcp_components_length,pcp_components_labels,pcp_canonical_def]
QED

Triviality pcp_join_sound:
  (!x y. R x y ==> R y x) /\ (!x y z. R x y /\ R y z ==> R x z) /\
  R a b /\ (!x. x < LENGTH ls ==> R x (EL x ls)) ==>
  !x. x < LENGTH ls ==> R x (EL x (pcp_join (a,b) ls))
Proof
  rw[pcp_join_def,LET_THM,EL_MAP] >>
  `R (EL a ls) (EL b ls) /\ R (EL b ls) (EL a ls)` by metis_tac[] >>
  rw[pcp_replace_def,MAX_DEF,MIN_DEF] >> metis_tac[]
QED

Theorem pcp_components_sound:
  (!x. R x x) /\ (!x y. R x y ==> R y x) /\
  (!x y z. R x y /\ R y z ==> R x z) ==>
  !es x. EVERY (λ(a,b). R a b) es /\ x < n ==> R x (EL x (pcp_components n es))
Proof
  strip_tac >> Induct_on `es` using SNOC_INDUCT >> simp[EL_GENLIST] >>
  PairCases >> simp[EVERY_SNOC] >> rpt strip_tac >>
  irule pcp_join_sound >> simp[] >> metis_tac[]
QED

Theorem pcp_canonical_unique:
  pcp_canonical ls /\ pcp_canonical ks /\ LENGTH ls = LENGTH ks /\
  (!x y. x < LENGTH ls /\ y < LENGTH ls ==>
    (EL x ls = EL y ls <=> EL x ks = EL y ks)) ==> ls = ks
Proof
  strip_tac >> irule LIST_EQ >> simp[] >> rpt strip_tac >>
  fs[pcp_canonical_def] >>
  rename1 `EL i ls = EL i ks` >>
  `EL i ls <= i /\ EL i ks <= i` by metis_tac[] >>
  `EL i ls < LENGTH ls /\ EL i ks < LENGTH ls` by decide_tac >>
  `EL (EL i ls) ks = EL i ks /\ EL (EL i ks) ls = EL i ls` by metis_tac[] >>
  `EL i ks <= EL i ls /\ EL i ls <= EL i ks` by metis_tac[] >> decide_tac
QED
