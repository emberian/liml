Theory holeFuturePair
Ancestors holeFutureCuts holeDonation holeFutureCertificate replyProtocolObservation
  list rich_list pred_set pair option

(* Keep the pair even when its inhabitants are identified at an intermediate
   cut. Equal residues mean no subsequent donation can tell them apart at
   that cut. The least separating experiment is determined by the new cut. *)
Definition hfp_pair_def:
  hfp_pair base a b =
    let gift = hd_probe base a b;
        x = rpo_at (gift ++ base) a;
        y = rpo_at (gift ++ base) b
    in if x = y then NONE else SOME (gift,x,y)
End

Theorem hfp_pair_joined:
  hfp_pair base a b = NONE <=> hd_residue base a = hd_residue base b
Proof
  simp[hfp_pair_def,LET_THM] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] hd_probe_exact,option_CLAUSES]
QED

Theorem hfp_pair_complete:
  hfp_pair base a b = NONE <=>
  !extra. rpo_at (extra ++ base) a = rpo_at (extra ++ base) b
Proof simp[hfp_pair_joined,hd_future_exact]
QED

Theorem hfp_pair_split:
  hfp_pair base a b = SOME (gift,x,y) <=>
    gift = hd_probe base a b /\ x = rpo_at (gift ++ base) a /\
    y = rpo_at (gift ++ base) b /\ x <> y
Proof simp[hfp_pair_def,LET_THM] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem hfp_pair_minimum:
  hfp_pair base a b = SOME (gift,x,y) ==>
  x <> y /\ !other. rpo_at (other ++ base) a <> rpo_at (other ++ base) b ==> set gift SUBSET set other
Proof simp[hfp_pair_split] >> metis_tac[hd_probe_least]
QED

Theorem hfp_probe_compose:
  hd_probe (gift ++ base) a b = hd_probe gift (hd_residue base a) (hd_residue base b)
Proof simp[hd_probe_def,hd_donation]
QED

Theorem hfp_pair_compose:
  hfp_pair (gift ++ base) a b = hfp_pair gift (hd_residue base a) (hd_residue base b)
Proof
  simp[hfp_pair_def,hfp_probe_compose,LET_THM,APPEND_ASSOC] >>
  metis_tac[hd_donation]
QED

Theorem hfp_join_persists:
  hfp_pair base a b = NONE ==> hfp_pair (gift ++ base) a b = NONE
Proof simp[hfp_pair_joined,hd_residue_compose]
QED

Triviality hfp_full:
  !d. set (rpo_needs d) SUBSET set cut ==> hd_residue cut d = OPTION_MAP (λx. (FST x,[])) d
Proof
  Cases >> simp[hd_residue_def] >> PairCases_on `x` >>
  simp[hd_residue_def,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF]
QED

Triviality hfp_project[simp]:
  !d. OPTION_MAP FST (hd_residue base d) = OPTION_MAP FST d
Proof Cases >> simp[hd_residue_def] >> PairCases_on `x` >> simp[hd_residue_def]
QED

(* Receipt history can distinguish two runs temporarily through the order or
   identity of unpaid facts. Exactly the underlying typed event survives
   every additional payment as a difference between future behaviors. *)
Theorem hfp_permanent_split:
  (!extra. hfp_pair (extra ++ base) a b <> NONE) <=>
  OPTION_MAP FST a <> OPTION_MAP FST b
Proof
  simp[hfp_pair_joined] >> reverse eq_tac >- metis_tac[hfp_project] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  qabbrev_tac `all = (rpo_needs a ++ rpo_needs b) ++ base` >>
  `set (rpo_needs a) SUBSET set all /\ set (rpo_needs b) SUBSET set all`
    by simp[Abbr`all`,SUBSET_DEF] >>
  qpat_x_assum `!extra. _` (qspec_then `rpo_needs a ++ rpo_needs b` mp_tac) >>
  qunabbrev_tac `all` >> simp[hfp_full] >> Cases_on `a` >> Cases_on `b` >> gvs[]
QED

Theorem hfp_source_pair:
  hfc_split n G vs p slots base l r gift x y <=>
  LENGTH l = n /\ LENGTH r = n /\
  hfp_pair base (hfc_view G vs p slots l) (hfc_view G vs p slots r) = SOME (gift,x,y)
Proof simp[hfc_split_def,LET_THM,hfp_pair_split]
QED
