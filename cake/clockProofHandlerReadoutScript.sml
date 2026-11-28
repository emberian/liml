Theory clockProofHandlerReadout
Ancestors clockProofReadout circleTransportOpenQuery clockProofHandlerObservations clockProofDegreeTranslation clockProofDegree
          circleTransportClaimDescent circleTransportObservation circleTransportWarrant
          circleTransport integer ml_translator
Libs preamble Cooper

(* An arbitrary observation P of the running closure's reply can be
   reconstructed from the sender's public key precisely when translating
   by d*m preserves P on the reachable sublattice d*Z. *)
Theorem cpt_handler_readout_factor:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl ==>
  ((?read. !k out. AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) ==>
                   P (ct_value out) = read (ctw_observation_key m k)) <=>
   !j:int. P (ct_value (cpt_degree p)*j + ct_value (cpt_degree p)* &m) =
           P (ct_value (cpt_degree p)*j))
Proof
  disch_then (fn h => simp[MATCH_MP cpt_handler_exact h,cpt_readout_factor])
QED

Theorem cpt_handler_readout_decoder:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl ==>
  ((!k out. AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) ==>
      P (ct_value out) = ctq_decode m (\j. P (ct_value (cpt_degree p)*j))
                              (ctw_observation_key m k)) <=>
   !j:int. P (ct_value (cpt_degree p)*j + ct_value (cpt_degree p)* &m) =
           P (ct_value (cpt_degree p)*j))
Proof disch_then (fn h => simp[MATCH_MP cpt_handler_exact h,GSYM cpt_readout_decoder])
QED

(* The raw observation x=1 has no period 2, yet its value on a doubled
   reply is uniformly false. Even the trivial sender observation suffices. *)
Theorem cpt_sparse_readout:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply (CPTThen CPTIncoming CPTIncoming)) cl ==>
  (?read. !k out. AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) ==>
                  (ct_value out = 1 <=> read (ctw_observation_key 1 k))) /\
  ~cto_period (\x:int. x=1) 2
Proof
  disch_then (fn h => pure_rewrite_tac[MATCH_MP cpt_handler_exact h]) >>
  conj_tac
  >- (qexists_tac `\k:num. F` >>
      simp[cpt_scale,cpt_degree_def,ct_add_value,ct_value_def] >>
      Cooper.COOPER_TAC) >>
  rewrite_tac[cto_period_def] >> BETA_TAC >>
  disch_then (qspec_then `1` mp_tac) >> simp[]
QED
