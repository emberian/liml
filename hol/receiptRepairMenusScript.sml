Theory receiptRepairMenus
Ancestors
  receiptRepairResidual receiptRepairAntichain dependentRepairSupport list pred_set

(* The executable enumeration orders its rows and the tokens within a row.
   These operations on its extensional menu forget both presentation orders. *)
Definition rrm_menu_def:
  rrm_menu p = drs_bundles (rrp_banks p)
End

Definition rrm_min_def:
  rrm_min fam = {s | s IN fam /\ !t. t IN fam ==> ~(t PSUBSET s)}
End

Theorem rrm_menu_member:
  s IN rrm_menu p <=> ?row. MEM row (rrp_banks p) /\ set row = s
Proof simp[rrm_menu_def,drs_bundles_def,IN_IMAGE] >> metis_tac[]
QED

Theorem rrm_menu_min:
  set (FLAT p) SUBSET U ==>
    (drs_min U (rrp_funds p) s <=> s IN rrm_menu p)
Proof
  simp[rrm_menu_member,rrp_banks_exact,drs_min_def] >>
  metis_tac[rrp_min_in_plan,SUBSET_TRANS]
QED

Triviality rrm_residual_inventory:
  set (FLAT (rrr_after h p)) SUBSET (set (FLAT p) UNION set h) DIFF set h
Proof
  simp[SUBSET_DEF,MEM_FLAT,rrr_after_def,MEM_FILTER,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >>
  metis_tac[]
QED

(* Minimize after taking differences: two original repairs may collapse to
   one, or a previously incomparable repair may strictly contain another. *)
Theorem rrm_residual:
  rrm_menu (rrr_after h p) = rrm_min (IMAGE (λs. s DIFF set h) (rrm_menu p))
Proof
  qabbrev_tac `U = set (FLAT p) UNION set h` >>
  `FINITE U /\ set (FLAT p) SUBSET U /\ set h SUBSET U` by simp[Abbr`U`] >>
  `set (FLAT (rrr_after h p)) SUBSET U DIFF set h` by simp[Abbr`U`,rrm_residual_inventory] >>
  `(λd. rrp_funds p (set h UNION d)) = rrp_funds (rrr_after h p)`
    by simp[FUN_EQ_THM,rrr_after_exact] >>
  once_rewrite_tac[EXTENSION] >> gen_tac >> simp[rrm_min_def,IN_IMAGE,PULL_EXISTS] >>
  qspecl_then [`U`,`rrp_funds p`,`set h`,`x`] mp_tac
    (Q.GENL [`U`,`P`,`kept`,`d`] drs_residual_min) >>
  simp[rrp_up,rrm_menu_min] >> metis_tac[]
QED

Theorem rrm_generates:
  rrp_funds p s <=> ?m. m IN rrm_menu p /\ m SUBSET s
Proof
  eq_tac >> strip_tac
  >- (drule rrr_extract >> simp[rrm_menu_min]) >>
  fs[rrm_menu_member,rrp_banks_exact,rrp_funds_def,SUBSET_DEF] >> metis_tac[]
QED

Triviality rrm_generated_menu:
  (!s. rrp_funds p s <=> ?m. m IN fam /\ m SUBSET s) ==>
  rrm_menu p = rrm_min fam
Proof
  strip_tac >> simp[EXTENSION,rrm_min_def] >> gen_tac >>
  qspecl_then [`λm. m IN fam`,`rrp_funds p`,`UNIV`,`x`] mp_tac
    (Q.GENL [`B`,`P`,`U`,`d`] drs_min_generators) >>
  simp[rrm_menu_min]
QED

Theorem rrm_and:
  rrm_menu (p ++ q) =
    rrm_min {s | ?a b. a IN rrm_menu p /\ b IN rrm_menu q /\ s = a UNION b}
Proof
  irule rrm_generated_menu >> simp[rrr_and_exact,rrm_generates,PULL_EXISTS] >>
  metis_tac[UNION_SUBSET]
QED

Theorem rrm_either:
  rrm_menu (rrr_either p q) = rrm_min (rrm_menu p UNION rrm_menu q)
Proof
  irule rrm_generated_menu >> simp[rrr_either_exact,rrm_generates] >> metis_tac[]
QED
