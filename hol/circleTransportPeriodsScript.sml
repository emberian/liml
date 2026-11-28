Theory circleTransportPeriods
Ancestors circleTransportObservation integer gcd arithmetic list
Libs Cooper

(* Adding a known period leaves exactly the same test on the other shift. *)
Theorem cto_period_translate:
  cto_period p d ==> (cto_period p (d+e) <=> cto_period p e)
Proof
  rw[cto_period_def] >>
  `!n:int. n + (d + e) = (n + e) + d` by Cooper.COOPER_TAC >>
  simp[]
QED

(* gcd induction exchanges the two shifts and performs the Euclidean
   addition step. It also proves the degenerate all-zero case. *)
Theorem cto_period_nat_gcd[local]:
  !m n. cto_period p (&m) /\ cto_period p (&n) <=>
        cto_period p (&(gcd m n))
Proof
  ho_match_mp_tac GCD_SUCfree_ind >> rpt conj_tac
  >- simp[cto_period_def]
  >- metis_tac[GCD_SYM]
  >- simp[]
  >> rpt gen_tac >> strip_tac >> simp[GSYM INT_ADD,GCD_ADD_R] >>
  metis_tac[cto_period_translate]
QED

Theorem cto_period_gcd:
  cto_period p d /\ cto_period p e <=>
    cto_period p (&(gcd (Num d) (Num e)))
Proof
  mp_tac (Q.SPECL [`Num d`,`Num e`] cto_period_nat_gcd) >>
  rw[Num_EQ_ABS,INT_ABS,cto_period_neg]
QED

Theorem cto_period_nat_multiple[local]:
  !a. cto_period p d ==> cto_period p (&a * d)
Proof
  Induct >- simp[cto_period_def] >>
  simp[ADD1,GSYM INT_ADD,INT_RDISTRIB] >>
  metis_tac[cto_period_translate]
QED

Theorem cto_period_multiple:
  cto_period p d ==> cto_period p (a * d)
Proof
  strip_tac >>
  STRUCT_CASES_TAC (Q.SPEC `a` INT_NUM_CASES) >>
  simp[INT_MUL_LNEG,cto_period_neg,cto_period_nat_multiple]
QED

Theorem cto_period_integer_span:
  cto_period p d /\ cto_period p e <=>
    !a b:int. cto_period p (a*d + b*e)
Proof
  eq_tac
  >- metis_tac[cto_period_multiple,cto_period_translate]
  >> strip_tac >>
  first_assum (mp_tac o Q.SPECL [`1`,`0`]) >>
  first_x_assum (mp_tac o Q.SPECL [`0`,`1`]) >> simp[]
QED

(* A finite inventory of winding discrepancies has one observation test. *)
Theorem cto_period_finite_gcd:
  !ds. EVERY (cto_period p) ds <=> cto_period p (&(FOLDR gcd 0 (MAP Num ds)))
Proof
  Induct >- simp[cto_period_def] >>
  simp[] >> gen_tac >>
  metis_tac[cto_period_gcd,NUM_OF_INT]
QED

(* The old and grown fibers act by opposite winding. Compare their actual
   transported tickets for two paths, without assuming either loop is a generator. *)
Theorem cto_two_windings:
  (!t. P (ct_value (ct_act F path t)) = P (ct_value (ct_act T path t))) /\
  (!t. P (ct_value (ct_act F other t)) = P (ct_value (ct_act T other t))) <=>
  cto_period P (&(gcd (Num (2 * ct_value (ct_degree path)))
                      (Num (2 * ct_value (ct_degree other)))))
Proof simp[cto_agree_period,cto_period_gcd,Num_neg]
QED
