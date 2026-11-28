Theory imageEditorSearch
Ancestors
  imageEditor list arithmetic option

Definition ies_layer_def:
  ies_layer alphabet 0 = [[]] /\
  ies_layer alphabet (SUC n) =
    FLAT (MAP (λa. MAP (CONS a) (ies_layer alphabet n)) alphabet)
End

Theorem ies_layer_exact:
  !n w. MEM w (ies_layer alphabet n) <=>
    LENGTH w = n /\ EVERY (λa. MEM a alphabet) w
Proof
  Induct >> Cases_on `w` >>
  simp[ies_layer_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Definition ies_first_def:
  ies_first alphabet diff 0 = FIND diff [[]] /\
  ies_first alphabet diff (SUC n) =
    case ies_first alphabet diff n of
      SOME w => SOME w | NONE => FIND diff (ies_layer alphabet (SUC n))
End

Triviality ies_find_none:
  !xs. FIND p xs = NONE <=> !v. MEM v xs ==> ~p v
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Triviality ies_find_some:
  !xs w. FIND p xs = SOME w ==> MEM w xs /\ p w
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem ies_no_difference:
  !n. ies_first alphabet diff n = NONE <=>
    !w. EVERY (λa. MEM a alphabet) w /\ LENGTH w <= n ==> ~diff w
Proof
  Induct >- (simp[ies_first_def,ies_find_none] >> metis_tac[LENGTH_NIL,listTheory.EVERY_DEF]) >>
  Cases_on `ies_first alphabet diff n` >>
  gvs[ies_first_def,ies_find_none,ies_layer_exact] >>
  metis_tac[arithmeticTheory.LESS_EQ_IFF_LESS_SUC,arithmeticTheory.LESS_OR_EQ,
            arithmeticTheory.LESS_EQ_TRANS,arithmeticTheory.LESS_EQ_SUC_REFL]
QED

Theorem ies_least_difference:
  !n w. ies_first alphabet diff n = SOME w ==>
    diff w /\ EVERY (λa. MEM a alphabet) w /\ LENGTH w <= n /\
    !u. EVERY (λa. MEM a alphabet) u /\ LENGTH u < LENGTH w ==> ~diff u
Proof
  Induct >- (simp[ies_first_def,FIND_thm] >> rw[] >> gvs[]) >>
  rpt gen_tac >> Cases_on `ies_first alphabet diff n` >> simp[ies_first_def] >>
  strip_tac >> imp_res_tac ies_find_some >> gvs[ies_layer_exact] >>
  metis_tac[ies_no_difference,arithmeticTheory.LESS_EQ_IFF_LESS_SUC,
            arithmeticTheory.LESS_EQ_TRANS,arithmeticTheory.LESS_EQ_SUC_REFL]
QED

(* The witness is an executable editor from the source theory: follow
   the returned observations, then expose the frame at that cut. *)
Definition ies_compare_def:
  ies_compare alphabet n l fl x r fr y =
    ies_first alphabet (λw. ie_view l fl x w <> ie_view r fr y w) n
End

Theorem ies_compare_exact:
  ies_compare alphabet n l fl x r fr y = NONE <=>
    ie_agree n (λa. MEM a alphabet) l fl x r fr y
Proof simp[ies_compare_def,ies_no_difference,ie_agree_def] >> metis_tac[]
QED

Theorem ies_separator_executes:
  ies_compare alphabet n l fl x r fr y = SOME w ==>
    ie_client (LENGTH w) l fl ie_probe x w <> ie_client (LENGTH w) r fr ie_probe y w /\
    !m. m < LENGTH w ==> ie_agree m (λa. MEM a alphabet) l fl x r fr y
Proof
  simp[ies_compare_def] >> strip_tac >> drule ies_least_difference >>
  simp[ie_probe_executes,ie_agree_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED
