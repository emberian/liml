Theory clockProofChartEqualityLaws
Ancestors clockProofChartDecision clockProofChartWindow clockProofChartTail clockProofChartEquality
          clockProofChartLaws clockProofChart clockProofDegree circleTransport integer arithmetic list

Triviality cpe_affine_tail:
  !c bound. cpe_cut c <= bound ==>
    ?a b:int. !n. bound < n ==> ct_value (cpc_apply c (CPos n)) = a * &n + b
Proof
  rpt strip_tac >> qspec_then `c` strip_assume_tac cpe_tail
  >- (qexistsl_tac [`0`,`b`] >> simp[] >> metis_tac[LESS_EQ_LESS_TRANS]) >>
  qexistsl_tac [`d`,`0`] >> simp[] >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Theorem cpe_same_exact:
  cpe_check a b = [6;1] <=> !k. cpc_apply a k = cpc_apply b k
Proof
  pure_rewrite_tac[cpe_check_yes,cpe_positive_ext] >>
  qabbrev_tac `cut = MAX (cpe_cut a) (cpe_cut b)` >>
  `cpe_cut a <= cut /\ cpe_cut b <= cut` by simp[Abbr`cut`] >>
  mp_tac (Q.INST [`f` |-> `λn. ct_value (cpc_apply a (CPos n))`,
    `g` |-> `λn. ct_value (cpc_apply b (CPos n))`] cpe_bounded_affine) >>
  simp[ct_value_injective] >> metis_tac[cpe_affine_tail]
QED

Theorem cpe_least_exact:
  (cpe_check a b = [6;0;n;cpt_zig x;cpt_zig y]) <=>
   0 < n /\ x = cpc_apply a (CPos n) /\ y = cpc_apply b (CPos n) /\ x <> y /\
   (!j. 0 < j /\ j < n ==> cpc_apply a (CPos j) = cpc_apply b (CPos j))
Proof
  pure_rewrite_tac[cpe_check_no] >>
  eq_tac >> strip_tac >> simp[] >> spose_not_then strip_assume_tac >>
  `!j. 0<j /\ j<=MAX (cpe_cut a) (cpe_cut b)+2 ==>
       cpc_apply a (CPos j) = cpc_apply b (CPos j)` by
    (rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  metis_tac[cpe_check_yes,cpe_same_exact]
QED
