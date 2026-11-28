Theory clockProofDegreeTranslation
Ancestors clockProofDegree circleTransport std_prelude ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [
  ct_difference_def, ct_add_def, ct_neg_def, cpt_degree_def
];
val apply_cert = translate cpt_apply_def;
val _ = if null (hyp apply_cert) andalso aconv (concl apply_cert)
    “(CPT_PROGRAM_TYPE --> CT_INT_TYPE --> CT_INT_TYPE) cpt_apply cpt_apply_v”
  then () else raise Fail "installing the proof transformer acquired a precondition";

(* Installation yields a closure before the vat has obtained a remote
   proof. One closure accepts every signed winding that later arrives. *)
Theorem cpt_installed:
  AppReturns (CPT_PROGRAM_TYPE p) cpt_apply_v
    ((CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p))
Proof ACCEPT_TAC (Q.SPEC `p` (BETA_RULE (ONCE_REWRITE_RULE [Arrow_def] apply_cert)))
QED

Theorem cpt_handler_scaled:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl /\
  ct_value out = ct_value (cpt_degree p) * ct_value k ==>
  AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out)
Proof
  simp[GSYM cpt_scale,ct_value_injective] >> rw[] >> fs[Arrow_def]
QED

val _ = List.app (ignore o translate) [cpt_zig_def, cpt_unzig_def, cpt_parity_def];
