Theory clockProofChartComparison
Ancestors clockProofChartEqualityExecution clockProofChartEqualityLaws clockProofChartDecode
          clockProofChartEquality clockProofChartWire clockProofChart clockProofHandlerObservations
          clockProofDegreeTranslation clockProofDegree circleTransportWarrant circleTransport ml_translator
Libs preamble

Definition cpe_query_def:
  cpe_query a b = 5::LENGTH (cpc_words a)::(cpc_words a ++ (LENGTH (cpc_words b)::cpc_words b))
End

Theorem cpe_native_handlers_match:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply a) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply b) g ==>
  (AppReturns (LIST_TYPE NUM (cpe_query a b)) cpe_execute_v (LIST_TYPE NUM [6;1]) <=>
   !k y. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE y) <=>
         AppReturns (CT_INT_TYPE k) g (CT_INT_TYPE y))
Proof
  strip_tac >> simp[cpe_native_execution,cpe_query_def,cpe_check_packet,cpe_same_exact] >>
  metis_tac[cpt_signed_handler_exact]
QED

Theorem cpe_native_least_ground_difference:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply a) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply b) g ==>
  (AppReturns (LIST_TYPE NUM (cpe_query a b)) cpe_execute_v
       (LIST_TYPE NUM [6;0;n;cpt_zig x;cpt_zig y]) <=>
   0<n /\ AppReturns (CT_INT_TYPE (CPos n)) f (CT_INT_TYPE x) /\
   AppReturns (CT_INT_TYPE (CPos n)) g (CT_INT_TYPE y) /\
   ctw_ground_claim [(r,u,ctw_observation_key 0 x)] r u 0 x /\
   ~ctw_ground_claim [(r,u,ctw_observation_key 0 x)] r u 0 y /\
   (!j. 0<j /\ j<n ==> !out. AppReturns (CT_INT_TYPE (CPos j)) f (CT_INT_TYPE out) <=>
                              AppReturns (CT_INT_TYPE (CPos j)) g (CT_INT_TYPE out)))
Proof
  strip_tac >>
  simp[cpe_native_execution,cpe_query_def,cpe_check_packet,cpe_least_exact,
       ctw_ground_claim_iff,ctw_exact_key_injective] >>
  metis_tac[cpt_signed_handler_exact]
QED
