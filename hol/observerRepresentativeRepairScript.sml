Theory observerRepresentativeRepair
Ancestors observerRefoliation dependentRepairSupport pred_set pair

(* The readout may identify distinct authorized endpoint positions. Coverage
   of all target readings counts those positions only through their images. *)
Definition orr_covers_def:
  orr_covers f D covered extra <=>
    oro_support f D SUBSET oro_support f (covered UNION extra)
End

Theorem orr_covers_debt:
  orr_covers f D covered extra <=>
  oro_new (oro_support f covered) (oro_support f D) SUBSET IMAGE f extra
Proof simp[orr_covers_def,oro_new_def,oro_support_def,IMAGE_UNION] >> SET_TAC[]
QED

(* Removing x fails precisely when x was the only representative of one
   still-needed reading. This local criterion works for infinite sets too. *)
Triviality orr_delete:
  wanted SUBSET IMAGE f s /\ x IN s ==>
  (~(wanted SUBSET IMAGE f (s DELETE x)) <=>
    f x IN wanted /\ !y. y IN s /\ f y = f x ==> y = x)
Proof simp[SUBSET_DEF,IN_IMAGE] >> metis_tac[]
QED

Theorem orr_minimal_image:
  drs_min D (λs. wanted SUBSET IMAGE f s) s <=>
  s SUBSET D /\ BIJ f s wanted
Proof
  `drs_up D (λs. wanted SUBSET IMAGE f s)`
    by (simp[drs_up_def] >> metis_tac[IMAGE_SUBSET,SUBSET_TRANS]) >>
  drule drs_min_local >> disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `wanted SUBSET IMAGE f s` >> simp[] >>
  fs[BIJ_DEF,SURJ_DEF,INJ_DEF,SUBSET_DEF,IN_IMAGE] >>
  metis_tac[orr_delete,SUBSET_DEF,IN_IMAGE]
QED

Theorem orr_representatives:
  drs_min D (orr_covers f D covered) s <=>
  s SUBSET D /\ BIJ f s (oro_new (oro_support f covered) (oro_support f D))
Proof
  `orr_covers f D covered =
     (λt. oro_new (oro_support f covered) (oro_support f D) SUBSET IMAGE f t)`
    by simp[FUN_EQ_THM,orr_covers_debt] >>
  simp[orr_minimal_image]
QED

Theorem orr_minimal_card:
  FINITE D /\ drs_min D (orr_covers f D covered) s ==>
  CARD s = CARD (oro_new (oro_support f covered) (oro_support f D))
Proof simp[orr_representatives] >> metis_tac[SUBSET_FINITE,FINITE_BIJ_CARD]
QED

(* A section of the surjection onto its image supplies one representative
   per missing reading. This is HOL choice and requires no finiteness. *)
Theorem orr_select:
  IMAGE f d SUBSET IMAGE f (c UNION s) ==>
  ?t. t SUBSET s /\ BIJ f t (IMAGE f d DIFF IMAGE f c)
Proof
  strip_tac >> qabbrev_tac `missing = IMAGE f d DIFF IMAGE f c` >>
  `missing SUBSET IMAGE f s` by (fs[Abbr`missing`,IMAGE_UNION,SUBSET_DEF] >> metis_tac[]) >>
  `SURJ f s (IMAGE f s)` by simp[] >>
  drule SURJ_INJ_INV >> disch_then (qx_choose_then `g` strip_assume_tac) >>
  qexists_tac `IMAGE g missing` >>
  fs[SUBSET_DEF,INJ_DEF] >> simp[SUBSET_DEF,IN_IMAGE,BIJ_DEF,INJ_DEF,SURJ_DEF] >>
  metis_tac[]
QED

Theorem orr_thin:
  s SUBSET D /\ orr_covers f D covered s ==>
  ?t. t SUBSET s /\ drs_min D (orr_covers f D covered) t
Proof
  strip_tac >>
  qpat_x_assum `orr_covers _ _ _ _` mp_tac >>
  pure_rewrite_tac[orr_covers_def,oro_support_def] >>
  disch_then (qx_choose_then `t` strip_assume_tac o MATCH_MP orr_select) >>
  qexists_tac `t` >> simp[orr_representatives,oro_new_def,oro_support_def] >>
  metis_tac[SUBSET_TRANS]
QED

Theorem orr_least_cost:
  FINITE D /\ drs_min D (orr_covers f D covered) minimal /\
  s SUBSET D /\ orr_covers f D covered s ==>
  CARD minimal <= CARD s
Proof
  strip_tac >> drule_all orr_thin >> strip_tac >>
  metis_tac[orr_minimal_card,SUBSET_FINITE,CARD_SUBSET]
QED

Triviality orr_exists_bool:
  (?x:bool. p x) <=> p T \/ p F
Proof
  eq_tac
  >- (disch_then (qx_choose_then `b` assume_tac) >> Cases_on `b` >> fs[]) >>
  strip_tac >- (qexists_tac `T` >> simp[]) >> qexists_tac `F` >> simp[]
QED

(* A paid false reading and two unoccupied true-reading positions. Each
   singleton settles the same debt; taking both introduces a redundant
   position. The two minimal sets themselves are distinguishable. *)
Theorem orr_duplicate_choices:
  let paid = {(F,F)};
      D = {(F,F); (T,F); (T,T)}
  in drs_min D (orr_covers FST D paid) {(T,F)} /\
     drs_min D (orr_covers FST D paid) {(T,T)} /\
     ~drs_min D (orr_covers FST D paid) {(T,F);(T,T)} /\
     {(T,F)} <> {(T,T)}
Proof
  simp[LET_THM,orr_representatives,oro_support_def,oro_new_def,BIJ_DEF,INJ_DEF,SURJ_DEF,
       SUBSET_DEF,EXTENSION,EXISTS_PROD,FORALL_PROD,orr_exists_bool,FORALL_BOOL]
QED
