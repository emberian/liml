Theory clockProofChartClosure
Ancestors clockProofChart clockProofTransformerExecution clockProofHandlerObservations
          clockProofDegreeTranslation clockProofDegree circleTransport circleTransportClaim ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofTransformerExecution";
val _ = use_full_type_names := false;
val _ = translate ct_magnitude_def;
val _ = translate cpc_set_def;
val apply_cert = translate cpc_apply_def;
val _ = if null (hyp apply_cert) andalso aconv (concl apply_cert)
    “(CPC_CHART_TYPE --> CT_INT_TYPE --> CT_INT_TYPE) cpc_apply cpc_apply_v”
  then () else raise Fail "installing the chart acquired a calling precondition";

Theorem cpc_installed:
  AppReturns (CPC_CHART_TYPE c) cpc_apply_v
    ((CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply c))
Proof ACCEPT_TAC (Q.SPEC `c` (BETA_RULE (ONCE_REWRITE_RULE [Arrow_def] apply_cert)))
QED

Triviality chart_represented:
  !c. ?v. CPC_CHART_TYPE c v
Proof
  Induct >> simp[theorem "CPC_CHART_TYPE_def",NUM_def,INT_def] >>
  metis_tac[cpt_signed_represented,cpt_program_represented]
QED

Theorem cpc_install_inhabited:
  ?cl. (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply c) cl
Proof
  mp_tac (Q.INST [`c` |-> `c`] cpc_installed) >>
  rw[AppReturns_def] >>
  qspec_then `c` strip_assume_tac chart_represented >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (qspec_then `[]` strip_assume_tac) >> metis_tac[]
QED

Theorem cpc_handlers_compose:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply a) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply b) g /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply (CPCCompose a b)) fg ==>
  (AppReturns (CT_INT_TYPE k) fg (CT_INT_TYPE out) <=>
   ?mid. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE mid) /\
         AppReturns (CT_INT_TYPE mid) g (CT_INT_TYPE out))
Proof metis_tac[cpt_signed_handler_exact,cpc_apply_def]
QED
