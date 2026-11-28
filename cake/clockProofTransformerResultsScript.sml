Theory clockProofTransformerResults
Ancestors clockProofRegraft circleTransportWarrant clockProofHandlerObservations clockProofDegreeTranslation clockProofTransformerExecution clockProofTransformerLaws clockProofTransformer
          clockProofDegree circleTransport wordWorkerResult ml_translator
Libs preamble

Triviality cpt_zig_eq:
  cpt_zig a = cpt_zig b <=> a = b
Proof metis_tac[cpt_unzig_zig]
QED

Theorem cpt_native_run:
  AppReturns (LIST_TYPE NUM (0::cpt_put p k)) cpt_execute_v
    (LIST_TYPE NUM [1;cpt_zig degree;cpt_zig output]) <=>
  degree = cpt_degree p /\ ct_value output = ct_value degree * ct_value k
Proof
  simp[cpt_native_execution,cpt_run_packet,cpt_run_def,cpt_zig_eq] >>
  metis_tac[cpt_scale,ct_value_injective]
QED

Theorem cpt_native_regraft:
  AppReturns (LIST_TYPE NUM (1::(cpt_put p k ++ cpt_put q l))) cpt_execute_v
    (LIST_TYPE NUM [2;cpt_zig x;cpt_zig y;full;projected]) <=>
  x = cpt_apply p k /\ y = cpt_apply q l /\
  full = (if x = y then 1 else 0) /\
  projected = (if cpt_parity x = cpt_parity y then 1 else 0)
Proof
  simp[cpt_native_execution,cpt_compare_packet,cpt_compare_def,cpt_zig_eq] >>
  metis_tac[]
QED

(* Compare independently installed handlers. The wire's two output words
   are precisely the signed answers those handlers return in isolation. *)
Theorem cpt_regraft_installed:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply q) g ==>
  (AppReturns (LIST_TYPE NUM (1::(cpt_put p k ++ cpt_put q l))) cpt_execute_v
    (LIST_TYPE NUM [2;cpt_zig x;cpt_zig y;full;projected]) <=>
   AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE x) /\
   AppReturns (CT_INT_TYPE l) g (CT_INT_TYPE y) /\
   full = (if x = y then 1 else 0) /\
   projected = (if cpt_parity x = cpt_parity y then 1 else 0))
Proof strip_tac >> simp[cpt_native_regraft] >> metis_tac[cpt_handler_exact]
QED

Triviality same_result:
  (x:'a) = y ==> (x = z <=> z = y)
Proof metis_tac[]
QED

(* On every receiving fact table, each bit certifies exactly the claims
   that can be reused after this pair of resident programs returns. *)
Theorem cpt_native_cut_claims:
  AppReturns (LIST_TYPE NUM (1::(cpt_put p k ++ cpt_put q l))) cpt_execute_v
    (LIST_TYPE NUM out) <=>
  out = [2; cpt_zig (cpt_apply p k); cpt_zig (cpt_apply q l);
     if (!fs. ctw_ground_claim fs r u 0 (cpt_apply p k) <=>
              ctw_ground_claim fs r u 0 (cpt_apply q l)) then 1 else 0;
     if (!fs. ctw_ground_claim fs r u 2 (cpt_apply p k) <=>
              ctw_ground_claim fs r u 2 (cpt_apply q l)) then 1 else 0]
Proof
  pure_rewrite_tac[cpt_native_execution,cpt_compare_packet] >>
  irule same_result >> MATCH_ACCEPT_TAC cpt_cut_regraft
QED

Theorem cpt_native_cut_products:
  AppReturns (LIST_TYPE NUM (1::(cpt_put p k ++ cpt_put q l))) cpt_execute_v
    (LIST_TYPE NUM out) <=>
  out = [2; cpt_zig (cpt_apply p k); cpt_zig (cpt_apply q l);
     if ct_value (cpt_degree p) * ct_value k = ct_value (cpt_degree q) * ct_value l then 1 else 0;
     if (ct_value (cpt_degree p) * ct_value k) % 2 =
        (ct_value (cpt_degree q) * ct_value l) % 2 then 1 else 0]
Proof
  pure_rewrite_tac[cpt_native_execution,cpt_compare_packet] >>
  irule same_result >> MATCH_ACCEPT_TAC cpt_numeric_regraft
QED

Theorem cpt_handler_cut_descent:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl ==>
  ((!k l. (!facts. ctw_ground_claim facts r u m k <=> ctw_ground_claim facts r u m l) ==>
          !x y. AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE x) /\
                AppReturns (CT_INT_TYPE l) cl (CT_INT_TYPE y) ==>
                !facts. ctw_ground_claim facts s v n x <=> ctw_ground_claim facts s v n y)
    <=> &n int_divides (ct_value (cpt_degree p) * &m))
Proof disch_then (fn h => simp[MATCH_MP cpt_handler_exact h,cpt_change_of_warrant])
QED

(* A failed port yields a specific challenge. Give the resident inputs m
   and zero, which every sender table treats alike. A single receiving
   fact pays the first resulting claim and cannot pay the second. *)
Theorem cpt_rejected_port_witness:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl /\
  ~(&n int_divides (ct_value (cpt_degree p) * &m)) ==>
  let a = cpt_apply p (CPos m);
      b = cpt_apply p (CPos 0);
      new = [(s,v,ctw_observation_key n a)] in
  (!old. ctw_ground_claim old r u m (CPos m) <=> ctw_ground_claim old r u m (CPos 0)) /\
  AppReturns (CT_INT_TYPE (CPos m)) cl (CT_INT_TYPE a) /\
  AppReturns (CT_INT_TYPE (CPos 0)) cl (CT_INT_TYPE b) /\
  ctw_ground_claim new s v n a /\ ~ctw_ground_claim new s v n b
Proof
  strip_tac >>
  `ct_observes m (CPos m) (CPos 0)` by simp[cpt_observes_divides,ct_value_def] >>
  `~ct_observes n (cpt_apply p (CPos m)) (cpt_apply p (CPos 0))`
    by simp[cpt_observes_divides,cpt_scale,ct_value_def] >>
  fs[ctw_observation_key_iff] >>
  simp[LET_THM,ctw_ground_claim_iff] >> metis_tac[cpt_handler_exact]
QED
