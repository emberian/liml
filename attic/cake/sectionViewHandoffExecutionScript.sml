Theory sectionViewHandoffExecution
Ancestors sectionViewService sectionViewInstallCapture sectionViewInstallHandoff sectionViewWire sectionViewInstallWire
  sectionViewInstall sectionDisclosureGrant ml_translator
Libs preamble

Triviality svq_feed_result:
  (?released. a = released /\ svq_service (1::(released ++ svw_put_query q)) = out) <=>
  svq_service (1::(a ++ svw_put_query q)) = out
Proof metis_tac[]
QED

(* A receiver can prepend the query opcode and append the method to the
   returned row words. No private grant fields cross into the second call. *)
Theorem svq_native_handoff:
  svi_valid rows hops /\ (selected \/ rows = []) ==>
  ((?released.
     AppReturns (LIST_TYPE NUM (svi_packet name rd selected rows origin hops)) svq_service_v
       (LIST_TYPE NUM released) /\
     AppReturns (LIST_TYPE NUM (1::(released ++ svw_put_query q))) svq_service_v
       (LIST_TYPE NUM out)) <=>
   svw_answer (sd_read [svi_project name rd selected rows origin hops] q) = out)
Proof
  disch_tac >> pure_rewrite_tac[svq_execution,svq_install_branch,svq_feed_result] >>
  simp[svq_service_def] >> metis_tac[svih_query_installed]
QED

Theorem svq_native_source_handoff:
  svi_valid rows hops /\ (selected \/ rows = []) /\
  classes point = svi_class selected rows /\ svi_archive rows paths ==>
  ((?released.
     AppReturns (LIST_TYPE NUM (svi_packet name rd selected rows origin hops)) svq_service_v
       (LIST_TYPE NUM released) /\
     AppReturns (LIST_TYPE NUM (1::(released ++ svw_put_query q))) svq_service_v
       (LIST_TYPE NUM out)) <=>
   svw_answer (sd_read [sdc_emit classes paths
     (SDGrant name point rd origin (MAP svi_grant_hop hops))] q) = out)
Proof metis_tac[svq_native_handoff,svi_project_emit]
QED

Theorem svq_native_capture_handoff:
  ALL_DISTINCT (MAP (λ(tok,off,idx,label). idx) (MAP svic_hop grants)) ==>
  ((?released.
     AppReturns (LIST_TYPE NUM (svi_packet name rd (IS_SOME (classes point))
       (svic_rows paths (classes point)) origin (MAP svic_hop grants))) svq_service_v
       (LIST_TYPE NUM released) /\
     AppReturns (LIST_TYPE NUM (1::(released ++ svw_put_query q))) svq_service_v
       (LIST_TYPE NUM out)) <=>
   svw_answer (sd_read [sdc_emit classes paths (SDGrant name point rd origin grants)] q) = out)
Proof
  strip_tac >>
  `IS_SOME (classes point) \/ svic_rows paths (classes point) = []`
    by (Cases_on `classes point` >> simp[svic_rows_def]) >>
  metis_tac[svq_native_handoff,svic_valid,svic_capture_exact]
QED

Theorem svq_native_install_response =
  Q.INST [`ws` |-> `2::xs`,`out` |-> `1::payload`] svq_execution
  |> SIMP_RULE (srw_ss()) [svq_service_def,svi_success_exact]
Theorem svq_native_query_response =
  Q.INST [`ws` |-> `1::xs`,`out` |-> `1::payload`] svq_execution
  |> SIMP_RULE (srw_ss()) [svq_service_def,svw_query_response_exact]
Theorem svq_native_install_refusal =
  Q.INST [`ws` |-> `2::xs`,`out` |-> `[0]`] svq_execution
  |> SIMP_RULE (srw_ss()) [svq_service_def,svi_refusal_exact]
Theorem svq_native_query_refusal =
  Q.INST [`ws` |-> `1::xs`,`out` |-> `[0]`] svq_execution
  |> SIMP_RULE (srw_ss()) [svq_service_def,svw_refusal_exact]
