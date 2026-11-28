Theory clockProofRegraft
Ancestors clockProofTransformerLaws clockProofTransformer clockProofDegree circleTransportWarrant circleTransport circleTransportClaim integer

Theorem cpt_observation_keys:
  ctw_observation_key 0 x = cpt_zig x /\ ctw_observation_key 2 x = cpt_parity x
Proof
  conj_tac
  >- (Cases_on `x` >> simp[ctw_observation_key_def,cpt_zig_def]) >>
  mp_tac (Q.INST [`m` |-> `2`] ctw_positive_observation_key) >>
  simp[GSYM cpt_parity_value]
QED

Theorem cpt_numeric_regraft:
  cpt_compare p k q l =
    [2; cpt_zig (cpt_apply p k); cpt_zig (cpt_apply q l);
     if ct_value (cpt_degree p) * ct_value k = ct_value (cpt_degree q) * ct_value l then 1 else 0;
     if (ct_value (cpt_degree p) * ct_value k) % 2 =
        (ct_value (cpt_degree q) * ct_value l) % 2 then 1 else 0]
Proof
  `(cpt_apply p k = cpt_apply q l) <=>
    ct_value (cpt_degree p) * ct_value k = ct_value (cpt_degree q) * ct_value l`
    by metis_tac[ct_value_injective,cpt_scale] >>
  `(cpt_parity (cpt_apply p k) = cpt_parity (cpt_apply q l)) <=>
    (ct_value (cpt_degree p) * ct_value k) % 2 =
    (ct_value (cpt_degree q) * ct_value l) % 2`
    by metis_tac[cpt_parity_value,INT_INJ,cpt_scale] >>
  simp[cpt_compare_def]
QED

(* Each bit classifies agreement of the two emitted proof warrants in every
   ground fact table available at that observation cut. *)
Theorem cpt_cut_regraft:
  cpt_compare p k q l =
    [2; cpt_zig (cpt_apply p k); cpt_zig (cpt_apply q l);
     if (!fs. ctw_ground_claim fs r u 0 (cpt_apply p k) <=>
              ctw_ground_claim fs r u 0 (cpt_apply q l)) then 1 else 0;
     if (!fs. ctw_ground_claim fs r u 2 (cpt_apply p k) <=>
              ctw_ground_claim fs r u 2 (cpt_apply q l)) then 1 else 0]
Proof
  simp[cpt_compare_def,ctw_warrant_indistinguishable,ctw_observation_key_iff,
       ctw_exact_key_injective,cpt_observation_keys]
QED

(* A constant remote path permits any two programs to agree. Every nonzero
   incoming winding separates any two distinct signed degrees at the full cut. *)
Theorem cpt_fixed_full_cut:
  (cpt_apply p k = cpt_apply q k) <=> k = CPos 0 \/ cpt_degree p = cpt_degree q
Proof
  `(k = CPos 0) <=> (ct_value k = 0)` by metis_tac[ct_value_injective,ct_value_def,INT_OF_NUM] >>
  metis_tac[ct_value_injective,cpt_scale,INT_EQ_RMUL]
QED

Theorem cpt_distinct_regraft:
  cpt_execute [1;1;0;2;2;2;0;2] = [2;2;1;0;1]
Proof EVAL_TAC
QED

(* Modulus zero denotes the full integer observation throughout. Hence the
   statement includes passage from or to an exact receiving cut. *)
Theorem cpt_observes_divides:
  ct_observes m x y <=> &m int_divides (ct_value x - ct_value y)
Proof
  Cases_on `m = 0`
  >- simp[ct_observes_def,INT_DIVIDES_0,INT_SUB_0,ct_value_injective] >>
  simp[ct_observes_def,ctw_magnitude_divisibility,ct_add_value,ct_neg_value,int_sub]
QED

Theorem cpt_projected_degree:
  (!k. ct_observes m (cpt_apply p k) (cpt_apply q k)) <=>
  ct_observes m (cpt_degree p) (cpt_degree q)
Proof
  eq_tac
  >- (disch_then (qspec_then `CPos 1` mp_tac) >> simp[cpt_unit_input]) >>
  simp[cpt_observes_divides,cpt_scale,GSYM INT_SUB_RDISTRIB,INT_DIVIDES_LMUL]
QED

(* This is the exact condition for a change of cut: for all indistinguishable
   remote inputs at modulus m, the executed program gives indistinguishable
   results at n. Necessity has an explicit separating pair, m and zero. *)
Theorem cpt_change_of_cut:
  (!k l. ct_observes m k l ==> ct_observes n (cpt_apply p k) (cpt_apply p l)) <=>
  &n int_divides (ct_value (cpt_degree p) * &m)
Proof
  simp[cpt_observes_divides,cpt_scale,GSYM INT_SUB_LDISTRIB] >>
  eq_tac
  >- (disch_then (qspecl_then [`CPos m`,`CPos 0`] mp_tac) >>
      simp[ct_value_def,INT_DIVIDES_REFL]) >>
  rpt strip_tac >>
  irule INT_DIVIDES_TRANS >>
  qexists_tac `ct_value (cpt_degree p) * &m` >> simp[] >>
  Cases_on `ct_value (cpt_degree p) = 0` >> simp[INT_DIVIDES_0,INT_DIVIDES_MUL_BOTH]
QED

Theorem cpt_change_of_warrant:
  (!k l. (!fs. ctw_ground_claim fs r u m k <=> ctw_ground_claim fs r u m l) ==>
         (!fs. ctw_ground_claim fs s v n (cpt_apply p k) <=>
               ctw_ground_claim fs s v n (cpt_apply p l))) <=>
  &n int_divides (ct_value (cpt_degree p) * &m)
Proof simp[ctw_warrant_indistinguishable,cpt_change_of_cut]
QED
