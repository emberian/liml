Theory clockProofChartTail
Ancestors clockProofChartEquality clockProofChartLaws clockProofChart
          clockProofDegree circleTransportClaim circleTransport integer arithmetic

Definition cpe_tail_at_def:
  cpe_tail_at M (h : num -> int) <=>
    (?b. !n. M < n ==> h n = b) \/ (?d. !n. M < n ==> h n = d * &n)
End

Definition cpe_positive_def:
  cpe_positive c n = ct_value (cpc_apply c (CPos n))
End

Triviality tail_weaken:
  cpe_tail_at M h /\ M <= B ==> cpe_tail_at B h
Proof rw[cpe_tail_at_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Triviality tail_agree:
  cpe_tail_at M h /\ (!n. M < n ==> h n = g n) ==> cpe_tail_at M g
Proof rw[cpe_tail_at_def] >> metis_tac[]
QED

Triviality positive_expand:
  0 < (s:num) ==> n <= s*n
Proof Cases_on `s` >> simp[MULT_CLAUSES]
QED

Triviality expand_above:
  0 < (s:num) /\ M < n ==> M < s*n
Proof strip_tac >> irule LESS_LESS_EQ_TRANS >> qexists_tac `n` >> simp[positive_expand]
QED

Triviality tail_stretch:
  cpe_tail_at M h /\ 0 < s ==> cpe_tail_at M (λn. h (s*n))
Proof
  PURE_REWRITE_TAC[cpe_tail_at_def] >> BETA_TAC >> strip_tac
  >- (disj1_tac >> qexists_tac `b` >> rpt strip_tac >>
      qpat_assum `!n. _` irule >> irule expand_above >> simp[]) >>
  disj2_tac >> qexists_tac `d * &s` >> rpt strip_tac >>
  `M < s*n` by (irule expand_above >> simp[]) >>
  qpat_assum `!n. _` (qspec_then `s*n` mp_tac) >>
  asm_simp_tac bool_ss [GSYM INT_MUL,INT_MUL_ASSOC]
QED

Triviality tail_negate:
  cpe_tail_at M h ==> cpe_tail_at M (λn. -h n)
Proof
  rw[cpe_tail_at_def] >- (disj1_tac >> qexists_tac `-b` >> simp[]) >>
  disj2_tac >> qexists_tac `-d` >> simp[GSYM INT_NEG_LMUL]
QED

(* Every nonzero signed degree maps positive magnitudes to one sign and
   expands them by a positive natural. *)
Triviality signed_stretch:
  d <> (0:int) ==>
  ?s rev. 0 < s /\ !n. ct_value (if rev then ct_neg (CPos (s*n)) else CPos (s*n)) = d * &n
Proof
  strip_tac >> mp_tac (Q.SPEC `d` INT_NUM_CASES) >> strip_tac >> gvs[]
  >- (qexistsl_tac [`n`,`F`] >> simp[ct_value_def,INT_MUL]) >>
  qexistsl_tac [`n`,`T`] >> simp[ct_neg_value,ct_value_def,GSYM INT_NEG_LMUL,INT_MUL]
QED

Triviality constant_inner:
  (!n. M < n ==> cpe_positive f n = b) ==> cpe_tail_at M (cpe_positive (CPCCompose f g))
Proof
  rw[cpe_tail_at_def] >> disj1_tac >>
  qspec_then `b` strip_assume_tac ct_value_onto >>
  qexists_tac `ct_value (cpc_apply g a)` >> rw[cpe_positive_def,cpc_apply_def] >>
  metis_tac[cpe_positive_def,ct_value_injective]
QED

Triviality slope_inner:
  (!n. M < n ==> cpe_positive f n = d * &n) /\ cpe_tail_at M (cpe_positive g) ==>
  cpe_tail_at M (cpe_positive (CPCCompose f g))
Proof
  strip_tac >> Cases_on `d=0`
  >- (irule constant_inner >> qexists_tac `0:int` >> gvs[]) >>
  drule signed_stretch >> strip_tac >>
  `!n. M < n ==> cpc_apply f (CPos n) =
     (if rev then ct_neg (CPos (s*n)) else CPos (s*n))`
    by metis_tac[ct_value_injective,cpe_positive_def] >>
  `cpe_tail_at M (λn. cpe_positive g (s*n))` by metis_tac[tail_stretch] >>
  Cases_on `rev` >> fs[]
  >- (irule tail_agree >> qexists_tac `λn. -(cpe_positive g (s*n))` >>
      conj_tac >- simp[cpe_positive_def,cpc_apply_def,cpc_odd,ct_neg_value] >>
      drule tail_negate >> simp[]) >>
  irule tail_agree >> qexists_tac `λn. cpe_positive g (s*n)` >>
  fs[cpe_positive_def,cpc_apply_def]
QED

Triviality tail_composition:
  cpe_tail_at M (cpe_positive f) /\ cpe_tail_at M (cpe_positive g) ==>
  cpe_tail_at M (cpe_positive (CPCCompose f g))
Proof
  strip_tac >> qpat_x_assum `cpe_tail_at M (cpe_positive f)`
    (strip_assume_tac o REWRITE_RULE[cpe_tail_at_def]) >> metis_tac[constant_inner,slope_inner]
QED

Triviality cut_tail:
  !c. cpe_tail_at (cpe_cut c) (cpe_positive c)
Proof
  Induct >> simp[cpe_cut_def]
  >- (simp[cpe_tail_at_def,cpe_positive_def,cpc_apply_def,cpt_scale,ct_value_def] >>
      metis_tac[])
  >- (simp[cpe_tail_at_def,cpe_positive_def,cpc_apply_def,cpc_set_def] >> metis_tac[])
  >- (gen_tac >> irule tail_agree >> qexists_tac `cpe_positive c'` >>
      conj_tac >- simp[cpe_positive_def,cpc_apply_def,ct_magnitude_def] >>
      irule tail_weaken >> qexists_tac `cpe_cut c'` >> simp[]) >>
  irule tail_composition >> conj_tac >> irule tail_weaken
  >- (qexists_tac `cpe_cut c` >> simp[]) >>
  qexists_tac `cpe_cut c'` >> simp[]
QED

Theorem cpe_tail:
  !c. (?b:int. !n. cpe_cut c < n ==> ct_value (cpc_apply c (CPos n)) = b) \/
      (?d:int. !n. cpe_cut c < n ==> ct_value (cpc_apply c (CPos n)) = d * &n)
Proof ACCEPT_TAC (REWRITE_RULE[cpe_tail_at_def,cpe_positive_def] cut_tail)
QED
