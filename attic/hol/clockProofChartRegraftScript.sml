Theory clockProofChartRegraft
Ancestors clockProofChartWireLaws clockProofChartWire clockProofChartLaws clockProofChart
          clockProofRegraft clockProofDegree circleTransportWarrant circleTransport integer arithmetic
Libs Cooper

Triviality cpc_negative_residue:
  m <> 0 ==> ((-(&a) % &m : int) = &(if a MOD m = 0 then 0 else m - a MOD m))
Proof
  strip_tac >>
  `&m <> (0:int)` by simp[] >>
  `-(&a) % &m = -(&(a MOD m)) % &m` by
    (mp_tac (Q.INST [`i` |-> `0:int`,`j` |-> `&a:int`,`k` |-> `&m:int`] INT_MOD_SUB) >>
     simp[INT_MOD]) >>
  Cases_on `a MOD m = 0` >> simp[] >>
  `a MOD m < m` by simp[] >>
  `a MOD m <= m /\ m - a MOD m < m` by decide_tac >>
  metis_tac[INT_MOD_NEG_NUMERATOR,INT_SUB,INT_MOD,LESS_MOD]
QED

Theorem cpc_key_correct:
  cpc_key m z = ctw_observation_key m z
Proof
  Cases_on `m = 0` >- simp[cpc_key_def,cpt_observation_keys] >>
  mp_tac (Q.INST [`x` |-> `z`] ctw_positive_observation_key) >>
  Cases_on `z` >> simp[cpc_key_def,ct_value_def,INT_MOD,cpc_negative_residue] >>
  metis_tac[INT_INJ]
QED

Theorem cpc_chart_regraft:
  cpc_compare a k b l =
    [4;cpt_zig (cpc_apply a k);cpt_zig (cpc_apply b l);
     if (!fs. ctw_ground_claim fs r u 0 (cpc_apply a k) <=>
              ctw_ground_claim fs r u 0 (cpc_apply b l)) then 1 else 0;
     if (!fs. ctw_ground_claim fs r u 2 (cpc_apply a k) <=>
              ctw_ground_claim fs r u 2 (cpc_apply b l)) then 1 else 0]
Proof
  simp[cpc_compare_def,ctw_warrant_indistinguishable,ctw_observation_key_iff,
       ctw_exact_key_injective,cpt_observation_keys]
QED

Theorem cpc_descent_pass:
  (cpc_key n (cpt_apply p (CPos 0)) = cpc_key n (cpt_apply p (CPos m))) <=>
  !k l. ct_observes m k l ==> ct_observes n (cpt_apply p k) (cpt_apply p l)
Proof
  simp[cpc_key_correct,GSYM ctw_observation_key_iff,cpt_change_of_cut,cpt_observes_divides,
       ct_value_def,cpt_scale,INT_DIVIDES_NEG]
QED

Theorem cpc_descent_certificate:
  cpc_descent p m n =
  [5;cpt_zig (cpt_degree p);
   if (!k l. (!fs. ctw_ground_claim fs r u m k <=> ctw_ground_claim fs r u m l) ==>
             (!fs. ctw_ground_claim fs s v n (cpt_apply p k) <=>
                   ctw_ground_claim fs s v n (cpt_apply p l))) then 1 else 0;
   0;cpt_zig (CPos m);ctw_observation_key m (CPos 0);ctw_observation_key m (CPos m);
   ctw_observation_key n (cpt_apply p (CPos 0));ctw_observation_key n (cpt_apply p (CPos m))]
Proof
  simp[cpc_descent_def,GSYM cpc_key_correct,ctw_warrant_indistinguishable,cpc_descent_pass,cpt_change_of_cut,INT_DIVIDES_0]
QED
