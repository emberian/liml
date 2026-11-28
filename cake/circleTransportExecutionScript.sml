Theory circleTransportExecution
Ancestors circleTransportWire circleTransportCodec circleTransportClaim
          circleTransportCut circleTransport std_prelude ml_translator exportEncoding list
Libs preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

(* Only the signed constructor arithmetic reaches the worker. The integer
   interpretation in circleTransport is used to prove the transport laws. *)
val _ = List.app (ignore o translate) [
  listTheory.APPEND, listTheory.LENGTH, listTheory.MAP, listTheory.REV_DEF,
  listTheory.TAKE_def, listTheory.DROP_def, listTheory.FILTER,
  listTheory.EVERY_DEF, listTheory.NULL,
  ct_difference_def, ct_add_def, ct_neg_def, ct_degree_def,
  REWRITE_RULE [listTheory.REVERSE_REV] ct_reverse_def, ct_act_def,
  ct_tip_def, ct_trace_def, ct_frame_def, ct_verify_def, ct_move_def,
  ct_reframe_def, ct_advance_def, ct_reclock_def,
  ct_magnitude_def, ct_observes_def, ct_claim_losses_def,
  ct_put_int_def, ct_get_int_def, ct_emit_ints_def, ct_take_ints_def,
  ct_put_path_def, ct_get_path_def,
  ctw_put_num_def, ctw_num_def, ctw_put_law_def, ctw_law_def,
  ctw_put_nums_def, ctw_nums_def, ctw_cat_def, ctw_pair_def,
  ctw_finish_def, ctw_put_frame_def, ctw_get_frame_def, ctw_read_def,
  ctw_parse_def, ctw_result_frame_def, ctw_claim_def, ctw_run_def
];

val _ = next_ml_names := ["ct_wire"];
val wire_cert = translate ct_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
             “(LIST_TYPE NUM --> LIST_TYPE NUM) ct_wire ct_wire_v” then ()
        else raise Fail "circle transport closure acquired a precondition";

Theorem ct_wire_returns:
  AppReturns (LIST_TYPE NUM input) ct_wire_v (LIST_TYPE NUM (ct_wire input))
Proof
  simp[BETA_RULE (REWRITE_RULE [Arrow_def] wire_cert)]
QED

val kernel_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val kernel_ast = ml_progLib.get_prog kernel_state;
Definition ct_ast_def:
  ct_ast = ^kernel_ast
End
Theorem ct_declarations =
  ml_progLib.get_Decls_thm kernel_state |> PURE_REWRITE_RULE [GSYM ct_ast_def]
Theorem ct_parse_roundtrip = Q.INST [`ds` |-> `ct_ast`] serialize_kernel_roundtrip

val worker_env = List.nth (snd (strip_comb (concl ct_declarations)), 3);
Theorem ct_lookup = ml_progLib.nsLookup_conv “nsLookup ^worker_env.v (Short «ct_wire»)”
