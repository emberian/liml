Theory sectionAttenuationService
Ancestors sectionViewService sectionViewWire sectionAttenuationWire sectionAttenuation
  sectionAttenuationWireCodec sectionAttenuationReply sectionAttenuationRoster
  wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "sectionViewService";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  optionTheory.IS_SOME_DEF, sar_depth_def, sar_slots_def, sat_index_def, sat_name_def, sat_source_def,
  sat_keyed_def, sat_rule_authorized_def, sat_authorized_def, sat_valid_def,
  sat_known_def, sat_match_def, sat_path_def, sat_emit_def, sat_compile_def,
  sat_apply_def, sat_step_query_def, sat_fields_def, sat_front_def, sat_trace_def,
  saw_get_hop_def, saw_get_rule_def, saw_get_body_def, saw_methods_def,
  saw_decode_def, svw_put_rows_def, svw_put_query_def, saw_put_trace_def,
  saw_reply_def, saw_service_def
];

(* The previously shipped service owns every opcode other than 3, including
   malformed legacy requests. Only the new opcode sees attenuation rules. *)
Definition saq_service_def:
  saq_service [] = svq_service [] /\
  saq_service (opn::xs) =
    if opn = 3 then saw_service (opn::xs) else svq_service (opn::xs)
End

val _ = next_ml_names := ["saq_service"];
val service_cert = translate saq_service_def;
val _ = if null (hyp service_cert) andalso aconv (concl service_cert)
  “(LIST_TYPE NUM --> LIST_TYPE NUM) saq_service saq_service_v”
  then () else raise Fail "section attenuation service acquired a calling precondition";
Theorem saq_execution = MATCH_MP word_worker_exact service_cert

Theorem saq_mode_three[simp]:
  saq_service (3::xs) = saw_service (3::xs)
Proof simp[saq_service_def]
QED

Theorem saq_legacy:
  (!ws. xs <> 3::ws) ==> saq_service xs = svq_service xs
Proof Cases_on `xs` >> simp[saq_service_def]
QED

Theorem saq_native_legacy:
  (!ws. xs <> 3::ws) ==>
  (AppReturns (LIST_TYPE NUM xs) saq_service_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM xs) svq_service_v (LIST_TYPE NUM out))
Proof simp[saq_execution,svq_execution,saq_legacy]
QED

Theorem saq_native_handshake:
  AppReturns (LIST_TYPE NUM [0]) saq_service_v (LIST_TYPE NUM [39;1])
Proof simp[saq_execution,saq_service_def,svq_service_def,svw_handshake]
QED

Theorem saq_native_attenuation:
  saw_methods methods /\ svw_wf rows ==>
  (AppReturns (LIST_TYPE NUM (saw_packet methods rows rules)) saq_service_v (LIST_TYPE NUM out) <=>
   saw_reply (sat_apply methods rows rules) (sat_trace methods rows rules) = out)
Proof
  `saq_service (saw_packet methods rows rules) = saw_service (saw_packet methods rows rules)`
    by simp[saw_packet_def] >>
  simp[saq_execution,saw_execute]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition saq_ast_def:
  saq_ast = ^(ml_progLib.get_prog program_state)
End
Theorem saq_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM saq_ast_def]
Theorem saq_parser_roundtrip = Q.INST [`ds` |-> `saq_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl saq_declarations)), 3);
Theorem saq_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «saq_service»)”
