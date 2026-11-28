Theory circleTransportWarrant
Ancestors circleTransportClaim circleTransport residentChecker residentCalculus integer arithmetic list
Libs Cooper

(* The positive-modulus branch is Euclidean remainder, including for negative
   tickets. Exact signed tickets are interleaved in the naturals so their
   values can appear directly in the vat's ground-fact table. *)
Definition ctw_observation_key_def:
  ctw_observation_key m x =
    if m = 0 then
      (case x of CPos n => 2*n | CNeg n => 2*n+1)
    else Num (ct_value x % &m)
End

Theorem ctw_divides_difference:
  !a b k:int. k <> 0 ==>
    (k int_divides (a - b) <=> a % k = b % k)
Proof
  rpt strip_tac >> eq_tac
  >- (rw[INT_DIVIDES] >>
      `a = m*k + b` by Cooper.COOPER_TAC >>
      metis_tac[INT_MOD_ADD_MULTIPLES])
  >> strip_tac >>
  `a = a/k*k + a%k /\ b = b/k*k + b%k` by metis_tac[INT_DIVISION] >>
  rw[INT_DIVIDES] >>
  qexists_tac `a/k - b/k` >>
  simp[INT_SUB_RDISTRIB] >> Cooper.COOPER_TAC
QED

Theorem ctw_magnitude_divisibility:
  m <> 0 ==>
  (ct_magnitude x MOD m = 0 <=> &m int_divides ct_value x)
Proof
  strip_tac >> Cases_on `x` >>
  PURE_REWRITE_TAC[ct_magnitude_def,ct_value_def,INT_DIVIDES_NEG] >>
  simp[INT_DIVIDES_MOD0,INT_MOD]
QED

Theorem ctw_exact_key_injective:
  ctw_observation_key 0 x = ctw_observation_key 0 y <=> x=y
Proof
  Cases_on `x` >> Cases_on `y` >> simp[ctw_observation_key_def] >> Cooper.COOPER_TAC
QED

Theorem ctw_positive_observation_key:
  m <> 0 ==> &(ctw_observation_key m x) = ct_value x % &m
Proof
  rw[ctw_observation_key_def] >>
  `0 <= ct_value x % &m` by
    (mp_tac (Q.SPECL [`ct_value x`,`&m`] INT_MOD_BOUNDS) >> simp[]) >>
  simp[]
QED

Theorem ctw_observation_key_iff:
  ct_observes m x y <=> ctw_observation_key m x = ctw_observation_key m y
Proof
  Cases_on `m = 0` >- simp[ct_observes_def,ctw_exact_key_injective] >>
  `&m <> (0:int)` by simp[] >>
  simp[ct_observes_def,ctw_magnitude_divisibility,ct_add_value,ct_neg_value,GSYM int_sub,
       ctw_divides_difference] >>
  metis_tac[ctw_positive_observation_key,INT_INJ]
QED

Definition ctw_ground_claim_def:
  ctw_ground_claim fs r q m ticket <=>
    rc_decide fs [] (RKnown r q (ctw_observation_key m ticket))
                    (RGround (RLit r) (RLit q))
End

Theorem ctw_ground_claim_iff:
  ctw_ground_claim fs r q m ticket <=>
    MEM (r,q,ctw_observation_key m ticket) fs
Proof simp[ctw_ground_claim_def,rc_decide_def,rc_context_check_def,rc_type_check_def,
           rc_infer_def,rc_admits_def]
QED

(* Every possible receiving cut treats the warrants identically iff they
   carry the same observation. A singleton evidence cut separates unequal
   payloads, including at the same local root and ordinal. *)
Theorem ctw_warrant_indistinguishable:
  (!fs. ctw_ground_claim fs r q m x <=> ctw_ground_claim fs r q m y) <=>
  ct_observes m x y
Proof
  simp[ctw_ground_claim_iff,ctw_observation_key_iff] >> eq_tac >> simp[] >>
  disch_then (qspec_then `[(r,q,ctw_observation_key m x)]` mp_tac) >> simp[]
QED

Theorem ctw_old_warrant_at_new_cut:
  ctw_ground_claim [(r,q,ctw_observation_key m (ct_act F (TAKE k p) z))]
                   r q m (ct_act T (TAKE k p) z) <=>
  (if m=0 then ct_degree (TAKE k p) = CPos 0
   else (2 * ct_magnitude (ct_degree (TAKE k p))) MOD m = 0)
Proof
  simp[ctw_ground_claim_iff] >>
  mp_tac (Q.INST [`seed` |-> `z`, `p` |-> `TAKE k p`] ct_opposite_ticket_claim) >>
  simp[ctw_observation_key_iff] >> metis_tac[]
QED


(* Repeated reads of an identical (cut,modulus) share the first claim slot.
   Keep every value in the continuation telescope, but ask for each absent
   ground only once, in order of its first request. *)
Definition ctw_ground_row_def:
  ctw_ground_row r law z p claims km =
    (r, THE (INDEX_OF km claims),
     ctw_observation_key (SND km) (ct_act law (TAKE (FST km) p) z))
End

Definition ctw_ground_holes_def:
  ctw_ground_holes fs r law z p claims =
    REVERSE (nub (REVERSE (FILTER (\t. ~MEM t fs)
       (MAP (ctw_ground_row r law z p claims) claims))))
End

Theorem ctw_hole_member_iff:
  MEM t (ctw_ground_holes fs r law z p claims) <=>
    ~MEM t fs /\ ?km. MEM km claims /\ t = ctw_ground_row r law z p claims km
Proof simp[ctw_ground_holes_def,MEM_nub,MEM_FILTER,MEM_MAP] >> metis_tac[]
QED

Theorem ctw_no_duplicate_asks:
  ALL_DISTINCT (ctw_ground_holes fs r law z p claims)
Proof simp[ctw_ground_holes_def,ALL_DISTINCT_REVERSE]
QED

Theorem ctw_donating_exactly_the_holes:
  ctw_ground_holes (fs ++ ctw_ground_holes fs r law z p claims)
                   r law z p claims = []
Proof
  Cases_on `ctw_ground_holes (fs ++ ctw_ground_holes fs r law z p claims) r law z p claims` >>
  simp[] >> rename1 `_ = bad::rest` >>
  `MEM bad (ctw_ground_holes (fs ++ ctw_ground_holes fs r law z p claims) r law z p claims)`
      by simp[] >>
  fs[ctw_hole_member_iff,MEM_APPEND] >> metis_tac[]
QED

(* EVAL can encounter a numeral here before reducing it to a SUC pattern. *)
Theorem ct_neg_pos_compute[compute]:
  ct_neg (CPos n) = if n = 0 then CPos 0 else CNeg (n-1)
Proof Cases_on `n` >> simp[ct_neg_def]
QED
