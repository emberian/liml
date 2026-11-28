Theory clockProofChartResults
Ancestors clockProofChartRegraft circleTransportWarrant circleTransport clockProofChartExecution clockProofChartClosure clockProofChartWireLaws
          clockProofChartWire clockProofTransformer clockProofChart clockProofHandlerObservations clockProofDegreeTranslation
          clockProofDegree ml_translator
Libs preamble

Triviality cpc_signed_words:
  cpt_zig x = cpt_zig y <=> x=y
Proof metis_tac[cpt_unzig_zig]
QED

Theorem cpc_packet_calls_installed:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply c) cl ==>
  (AppReturns (LIST_TYPE NUM (2::cpc_put c k)) cpc_execute_v
       (LIST_TYPE NUM [3;cpt_zig out]) <=>
   AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out))
Proof disch_then (fn h => simp[cpc_native_execution,cpc_run_packet,cpc_signed_words,
                               MATCH_MP cpt_signed_handler_exact h])
QED

Theorem cpc_packet_compares_installed:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply a) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply b) g ==>
  (AppReturns (LIST_TYPE NUM (3::(cpc_put a k ++ cpc_put b l))) cpc_execute_v
       (LIST_TYPE NUM [4;cpt_zig x;cpt_zig y;full;projected]) <=>
   AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE x) /\
   AppReturns (CT_INT_TYPE l) g (CT_INT_TYPE y) /\
   full=(if x=y then 1 else 0) /\
   projected=(if cpt_parity x=cpt_parity y then 1 else 0))
Proof
  strip_tac >>
  simp[cpc_native_execution,cpc_compare_packet,cpc_compare_def,cpc_signed_words] >>
  metis_tac[cpt_signed_handler_exact]
QED

Triviality same_packet:
  (x:'a) = y ==> (x = z <=> z = y)
Proof metis_tac[]
QED

Theorem cpc_regraft_ground:
  AppReturns (LIST_TYPE NUM (3::(cpc_put a k ++ cpc_put b l))) cpc_execute_v
    (LIST_TYPE NUM out) <=>
  out = [4; cpt_zig (cpc_apply a k); cpt_zig (cpc_apply b l);
     if (!fs. ctw_ground_claim fs r u 0 (cpc_apply a k) <=>
              ctw_ground_claim fs r u 0 (cpc_apply b l)) then 1 else 0;
     if (!fs. ctw_ground_claim fs r u 2 (cpc_apply a k) <=>
              ctw_ground_claim fs r u 2 (cpc_apply b l)) then 1 else 0]
Proof
  pure_rewrite_tac[cpc_native_execution,cpc_compare_packet] >>
  irule same_packet >> MATCH_ACCEPT_TAC cpc_chart_regraft
QED

Theorem cpc_native_descent:
  AppReturns (LIST_TYPE NUM (4::LENGTH (cpt_words p)::(cpt_words p ++ [m;n]))) cpc_execute_v
    (LIST_TYPE NUM out) <=>
  out = [5;cpt_zig (cpt_degree p);
   if (!k l. (!fs. ctw_ground_claim fs r u m k <=> ctw_ground_claim fs r u m l) ==>
             (!fs. ctw_ground_claim fs s v n (cpt_apply p k) <=>
                   ctw_ground_claim fs s v n (cpt_apply p l))) then 1 else 0;
   0;cpt_zig (CPos m);ctw_observation_key m (CPos 0);ctw_observation_key m (CPos m);
   ctw_observation_key n (cpt_apply p (CPos 0));ctw_observation_key n (cpt_apply p (CPos m))]
Proof
  pure_rewrite_tac[cpc_native_execution,cpc_descent_packet] >>
  irule same_packet >> MATCH_ACCEPT_TAC cpc_descent_certificate
QED
