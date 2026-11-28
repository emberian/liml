Theory clockProofChartLaws
Ancestors clockProofChart clockProofDegree circleTransport circleTransportClaim integer

Theorem cpc_set_neg:
  cpc_set s (ct_neg x) = ct_neg (cpc_set s x)
Proof Cases_on `x` >> Cases_on `n` >> simp[cpc_set_def,ct_neg_def,ct_add_group]
QED

Theorem cpc_magnitude_neg:
  ct_magnitude (ct_neg x) = ct_magnitude x
Proof Cases_on `x` >> Cases_on `n` >> simp[ct_neg_def,ct_magnitude_def]
QED

Theorem cpc_pointed:
  !c. cpc_apply c (CPos 0) = CPos 0
Proof
  Induct >> simp[cpc_apply_def,cpc_set_def,ct_magnitude_def] >>
  simp[GSYM ct_value_injective,cpt_scale,ct_value_def]
QED

Theorem cpc_odd:
  !c k. cpc_apply c (ct_neg k) = ct_neg (cpc_apply c k)
Proof
  Induct >> simp[cpc_apply_def,cpc_set_neg,cpc_magnitude_neg] >>
  rpt gen_tac >> TRY (IF_CASES_TAC >> simp[] >> NO_TAC) >>
  simp[GSYM ct_value_injective,cpt_scale,ct_neg_value,INT_NEG_RMUL]
QED

Theorem cpc_composition:
  cpc_apply (CPCCompose f g) = cpc_apply g o cpc_apply f
Proof simp[FUN_EQ_THM,cpc_apply_def]
QED

(* A chart can distinguish different positive magnitudes even if they
   previously ran the same signed-degree program. *)
Theorem cpc_nonuniform:
  ~?p. !k. cpc_apply (CPCAt 1 (CPCSet (CPos 3)) (CPCLinear CPTIncoming)) k = cpt_apply p k
Proof
  strip_tac >>
  first_assum (qspec_then `CPos 1` mp_tac) >>
  first_x_assum (qspec_then `CPos 2` mp_tac) >>
  simp[cpc_apply_def,cpc_set_def,ct_magnitude_def,cpt_apply_def,cpt_unit_input] >>
  rpt strip_tac >>
  mp_tac (Q.SPECL [`p`,`CPos 2`] cpt_scale) >> simp[ct_value_def]
QED
