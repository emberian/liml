Theory sectionDisclosureProbe
Ancestors sectionDisclosure sectionDisclosureDialogue combin list rich_list pair alist option arithmetic sorting relation pred_set

(* Enumerate actual route keys, including sparse ones. When an alias occurs
   twice in the roster, only the row returned by its public lookup is used. *)
Definition sdp_keys_def:
  sdp_keys (paths:(num # num) list) = QSORT $<= (nub (MAP FST paths))
End

Triviality sdp_key_member:
  MEM k (sdp_keys paths) <=> MEM k (MAP FST paths)
Proof simp[sdp_keys_def,QSORT_MEM,MEM_nub]
QED

(* The first diagnostic must not reveal the order or multiplicity used
   to serialize a route map. Equal public maps get identical probe order. *)
Theorem sdp_keys_equal:
  (!k. ALOOKUP ps k = ALOOKUP qs k) ==> sdp_keys ps = sdp_keys qs
Proof
  strip_tac >> simp[sdp_keys_def] >>
  `total (($<=):num -> num -> bool) /\ transitive (($<=):num -> num -> bool) /\
    antisymmetric (($<=):num -> num -> bool)` by
    (simp[total_def,transitive_def,antisymmetric_def] >> decide_tac) >>
  simp[QSORT_eq_if_PERM] >>
  irule PERM_ALL_DISTINCT >> simp[nub_set,EXTENSION] >> metis_tac[ALOOKUP_NONE]
QED

Definition sdp_alias_def:
  sdp_alias rows a =
    SDMember a :: SDReading a :: SDOrigin a ::
    MAP (SDStep a) (sdp_keys (sd_paths (sd_at rows a)))
End

Definition sdp_basis_def:
  sdp_basis rows =
    MAP SDSlot (COUNT_LIST (LENGTH rows)) ++
    FLAT (MAP (sdp_alias rows) (sd_labels rows))
End

Theorem sdp_basis_members:
  (MEM (SDSlot i) (sdp_basis rows) <=> i < LENGTH rows) /\
  (MEM (SDMember a) (sdp_basis rows) <=> MEM a (sd_labels rows)) /\
  (MEM (SDReading a) (sdp_basis rows) <=> MEM a (sd_labels rows)) /\
  (MEM (SDOrigin a) (sdp_basis rows) <=> MEM a (sd_labels rows)) /\
  (MEM (SDStep a k) (sdp_basis rows) <=>
     MEM a (sd_labels rows) /\ MEM k (MAP FST (sd_paths (sd_at rows a))))
Proof
  simp[sdp_basis_def,MEM_MAP,MEM_FLAT,PULL_EXISTS,sdp_alias_def,MEM_COUNT_LIST,sdp_key_member] >>
  metis_tac[]
QED

Theorem sdp_basis_equal:
  sd_equal left right ==> sdp_basis left = sdp_basis right
Proof
  simp[sd_equal_def,sdp_basis_def] >> strip_tac >>
  `LENGTH left = LENGTH right` by metis_tac[sd_labels_def,LENGTH_MAP] >>
  simp[] >> AP_TERM_TAC >> irule MAP_CONG >> simp[sdp_alias_def] >>
  metis_tac[sd_row_equal_def,sdp_keys_equal]
QED

Definition sdp_compare_def:
  sdp_compare allowed left right =
    FIND (λq. allowed q /\ sd_read left q <> sd_read right q)
         (sdp_basis left ++ sdp_basis right)
End

Triviality sdp_find_none:
  !xs. FIND p xs = NONE <=> !q. MEM q xs ==> ~p q
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Triviality sdp_find_some:
  !xs q. FIND p xs = SOME q ==> MEM q xs /\ p q
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem sdp_witness:
  sdp_compare allowed left right = SOME q ==>
    allowed q /\ sd_read left q <> sd_read right q /\
    (MEM q (sdp_basis left) \/ MEM q (sdp_basis right))
Proof simp[sdp_compare_def] >> strip_tac >> drule sdp_find_some >> simp[]
QED

(* Every query outside this finite list has exactly the empty view's answer.
   An absent handle and an explicitly exported local zero remain distinct. *)
Theorem sdp_outside:
  ~MEM q (sdp_basis rows) ==> sd_read rows q = sd_read [] q
Proof
  Cases_on `q` >> simp[sdp_basis_members] >> strip_tac >>
  simp[sd_read_def,sd_missing,sd_origin_def,sd_value_def,sd_paths_def] >>
  TRY (simp[sd_at_def,sd_labels_def,sd_paths_def,sd_origin_def,sd_value_def,oEL_THM] >> NO_TAC) >>
  fs[GSYM ALOOKUP_NONE] >> simp[sd_at_def,sd_paths_def]
QED

Theorem sdp_compare_exact:
  sdp_compare allowed left right = NONE <=>
    !q. allowed q ==> sd_read left q = sd_read right q
Proof
  simp[sdp_compare_def,sdp_find_none,MEM_APPEND] >>
  metis_tac[sdp_outside]
QED

Theorem sdp_full_compare:
  sdp_compare (λq. T) left right = NONE <=> sd_equal left right
Proof simp[sdp_compare_exact,sd_public_equal]
QED

Theorem sdp_counterexample:
  (?q. sdp_compare allowed left right = SOME q) <=>
  ?q. allowed q /\ sd_read left q <> sd_read right q
Proof
  Cases_on `sdp_compare allowed left right` >>
  metis_tac[sdp_compare_exact,sdp_witness,NOT_SOME_NONE]
QED

Theorem sdp_compare_congruence:
  sd_equal left left' /\ sd_equal right right' ==>
    sdp_compare allowed left right = sdp_compare allowed left' right'
Proof
  strip_tac >>
  `sd_read left = sd_read left' /\ sd_read right = sd_read right'` by
    simp[FUN_EQ_THM,sd_public_equal] >>
  `sdp_basis left = sdp_basis left' /\ sdp_basis right = sdp_basis right'`
    by metis_tac[sdp_basis_equal] >>
  simp[sdp_compare_def]
QED

Theorem sdp_dialogue_exact:
  sdp_compare allowed left right = NONE <=>
    !choose fuel. sdd_allowed allowed choose ==>
      sdd_play fuel allowed (sd_read left) choose [] =
      sdd_play fuel allowed (sd_read right) choose []
Proof simp[sdp_compare_exact,GSYM sdd_full_abstraction]
QED

Theorem sdp_one_step:
  sdp_compare allowed left right = SOME q ==>
    sdd_play 1 allowed (sd_read left) (K (SOME q)) [] <>
    sdd_play 1 allowed (sd_read right) (K (SOME q)) []
Proof strip_tac >> drule sdp_witness >> simp[sdd_one_query]
QED
