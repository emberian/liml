Theory strategyExecution
Ancestors
  requestMoveExecution strategyWire strategySearch strategyAdmission vatWire vatTranslation ml_translator

(* These statements mention the actual worker closure and the bytes sent by
   an arbitrary client.  A parse failure and an impossible game have
   disjoint replies.  A winning reply carries the partial policy itself. *)
Theorem translated_policy_result:
  AppReturns (LIST_TYPE NUM (24::ws)) vat_wire_v (LIST_TYPE NUM (us_result out)) <=>
    ?t. ws = us_pack t /\ ss_solve t = out
Proof simp[worker_returns_exact,vat_wire_def,us_wire_result_exact]
QED

Theorem translated_policy_malformed:
  AppReturns (LIST_TYPE NUM (24::ws)) vat_wire_v (LIST_TYPE NUM [2]) <=>
    us_parse ws = NONE
Proof
  simp[worker_returns_exact,vat_wire_def,us_wire_with_def] >>
  Cases_on `us_parse ws` >> simp[] >>
  Cases_on `ss_solve x` >> simp[us_result_def]
QED

Theorem translated_policy_impossible:
  AppReturns (LIST_TYPE NUM (24::us_pack t)) vat_wire_v (LIST_TYPE NUM [0]) <=>
    ~?pol. us_holds pol t
Proof
  simp[worker_returns_exact,vat_wire_def,us_plan_packet] >>
  mp_tac (SPEC_ALL ss_solve_exists) >>
  Cases_on `ss_solve t` >> simp[us_result_def]
QED

Theorem translated_policy_winner:
  AppReturns (LIST_TYPE NUM (24::ws)) vat_wire_v (LIST_TYPE NUM (1::pack_pairs row)) ==>
    ?t. ws = us_pack t /\ us_consistent row /\ us_holds (us_policy row) t /\
        !pol. us_matches pol row ==> us_holds pol t
Proof
  `1::pack_pairs row = us_result (SOME row)` by simp[us_result_def] >>
  asm_simp_tac (bool_ss) [translated_policy_result] >>
  metis_tac[ss_solve_guarantee]
QED

Theorem translated_policy_extension:
  AppReturns (LIST_TYPE NUM (25::ws)) vat_wire_v (LIST_TYPE NUM (us_result out)) <=>
    ?row t. us_consistent row /\ ws = us_extension_packet row t /\ ss_extend row t = out
Proof simp[worker_returns_exact,vat_wire_def,us_extend_wire_result_exact]
QED

Theorem translated_extension_impossible:
  us_consistent row ==>
  (AppReturns (LIST_TYPE NUM (25::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [0]) <=>
   ~?f. us_matches f row /\ us_holds f t)
Proof
  strip_tac >>
  `vat_wire (25::us_extension_packet row t) = us_result (ss_extend row t)`
    by simp[vat_wire_def,us_extend_packet] >>
  `(us_result (ss_extend row t) = [0]) <=> ~IS_SOME (ss_extend row t)`
    by (Cases_on `ss_extend row t` >> simp[us_result_def]) >>
  metis_tac[worker_returns_exact,ss_extend_exists]
QED

Theorem translated_extension_guarantee:
  AppReturns (LIST_TYPE NUM (25::ws)) vat_wire_v (LIST_TYPE NUM (1::pack_pairs q)) ==>
    ?row t. ws = us_extension_packet row t /\
      us_consistent row /\ us_consistent q /\
      !f. us_matches f q ==> us_matches f row /\ us_holds f t
Proof
  `1::pack_pairs q = us_result (SOME q)` by simp[us_result_def] >>
  asm_simp_tac (bool_ss) [translated_policy_extension] >>
  metis_tac[ss_extend_guarantee]
QED

Theorem translated_extension_malformed:
  AppReturns (LIST_TYPE NUM (25::ws)) vat_wire_v (LIST_TYPE NUM [2]) <=>
    !row t. us_consistent row ==> ws <> us_extension_packet row t
Proof simp[worker_returns_exact,vat_wire_def,us_extend_wire_parse_failure]
QED

Theorem translated_policy_admission:
  us_consistent row ==>
  (AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM out) <=>
   sa_admit row t = out)
Proof
  strip_tac >>
  `us_extension_parse (us_extension_packet row t) = SOME (row,t)`
    by simp[us_extension_parse_exact] >>
  simp[worker_returns_exact,vat_wire_def,do_policy_admission_def]
QED

Theorem translated_certificate_malformed:
  AppReturns (LIST_TYPE NUM (26::ws)) vat_wire_v (LIST_TYPE NUM [2]) <=>
    us_extension_parse ws = NONE
Proof
  simp[worker_returns_exact,vat_wire_def,do_policy_admission_def] >>
  Cases_on `us_extension_parse ws` >> simp[] >> PairCases_on `x` >>
  simp[sa_admit_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem translated_policy_certified:
  us_consistent row ==>
  (AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [1]) <=>
   !f. us_matches f row ==> us_holds f t)
Proof
  strip_tac >> simp[translated_policy_admission,sa_admit_def,sa_covers_exact] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem translated_certificate_counterexample:
  AppReturns (LIST_TYPE NUM (26::ws)) vat_wire_v (LIST_TYPE NUM [0;fallback]) ==>
  ?row t. ws = us_extension_packet row t /\ us_consistent row /\
    us_matches (sa_complete row fallback) row /\ ~us_holds (sa_complete row fallback) t
Proof
  Cases_on `us_extension_parse ws` >-
    simp[worker_returns_exact,vat_wire_def,do_policy_admission_def] >>
  PairCases_on `x` >> simp[worker_returns_exact,vat_wire_def,do_policy_admission_def] >>
  metis_tac[us_extension_parse_exact,sa_admit_observation]
QED

(* An independently hosted recipient can replay either kind of winning
   certificate on the same arena with a single structural pass. *)
Theorem translated_fresh_certificate_replays:
  AppReturns (LIST_TYPE NUM (24::us_pack t)) vat_wire_v (LIST_TYPE NUM (1::pack_pairs row)) ==>
  AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [1])
Proof
  strip_tac >>
  `ss_solve t = SOME row` by
    (`us_result (ss_solve t) = us_result (SOME row)` by
       gvs[worker_returns_exact,vat_wire_def,us_result_def] >>
     metis_tac[us_result_injective]) >>
  metis_tac[translated_policy_certified,ss_solve_guarantee]
QED

Theorem translated_extended_certificate_replays:
  us_consistent old /\
  AppReturns (LIST_TYPE NUM (25::us_extension_packet old t)) vat_wire_v (LIST_TYPE NUM (1::pack_pairs row)) ==>
  AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [1])
Proof
  strip_tac >>
  `ss_extend old t = SOME row` by
    (`us_result (ss_extend old t) = us_result (SOME row)` by
       gvs[worker_returns_exact,vat_wire_def,us_extend_packet,us_result_def] >>
     metis_tac[us_result_injective]) >>
  metis_tac[translated_policy_certified,ss_extend_guarantee]
QED
