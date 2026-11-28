Theory clockProofReadout
Ancestors clockProofRegraft clockProofDegree circleTransportOpenQuery
          circleTransportClockMemory circleTransportClaimDescent circleTransportPeriods
          circleTransportObservation circleTransportWarrant circleTransport
          gcd divides integer

(* For an arbitrary readout, only points in the image of this particular
   proof program need agree after one change by the source period. *)
Theorem cpt_readout_decoder:
  (!z:int. read (ct_value (cpt_degree p) * z + ct_value (cpt_degree p) * &m) =
           read (ct_value (cpt_degree p) * z)) <=>
  !k. read (ct_value (cpt_apply p k)) =
      ctq_decode m (λz. read (ct_value (cpt_degree p) * z)) (ctw_observation_key m k)
Proof
  mp_tac (Q.INST [`read` |-> `λz:int. read (ct_value (cpt_degree p) * z)`] ctq_concrete_decoder) >>
  simp[cto_period_def,INT_LDISTRIB,cpt_scale]
QED

Theorem cpt_readout_factor:
  (?by_key. !k. read (ct_value (cpt_apply p k)) = by_key (ctw_observation_key m k)) <=>
  (!z:int. read (ct_value (cpt_degree p) * z + ct_value (cpt_degree p) * &m) =
           read (ct_value (cpt_degree p) * z))
Proof
  mp_tac (Q.INST [`P` |-> `λz:int. read (ct_value (cpt_degree p) * z)`] ctw_periodic_factor) >>
  simp[cto_period_def,INT_LDISTRIB,cpt_scale] >> metis_tac[]
QED
