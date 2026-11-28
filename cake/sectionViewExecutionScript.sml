Theory sectionViewExecution
Ancestors chartSafetyFramesTranslation sectionViewWire sectionDisclosure
  sectionDisclosureInterface sectionDisclosureObservations wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyFramesTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  alistTheory.ALOOKUP_def, sd_labels_def, sd_at_def, sd_value_def, sd_origin_def,
  sd_paths_def, sd_local_def
];
Theorem svw_read_certificate =
  translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] sd_read_def)

val _ = List.app (ignore o translate) [
  svw_get_handle_def, svw_get_row_def, svw_get_rows_def, svw_wf_def,
  svw_get_query_def, optionTheory.OPTION_MAP_DEF, svw_decode_def, svw_answer_def
];
val _ = next_ml_names := ["svw_service"];
val service_cert = translate svw_service_def;
val _ = if null (hyp service_cert) andalso aconv (concl service_cert)
  “(LIST_TYPE NUM --> LIST_TYPE NUM) svw_service svw_service_v”
  then () else raise Fail "section view reader acquired a calling precondition";

Theorem svw_execution = MATCH_MP word_worker_exact service_cert

Theorem svw_native_query:
  svw_wf rows ==>
  (AppReturns (LIST_TYPE NUM (svw_packet rows q)) svw_service_v (LIST_TYPE NUM out) <=>
   svw_answer (sd_read rows q) = out)
Proof simp[svw_execution,svw_execute]
QED

Theorem svw_native_response =
  Q.INST [`out` |-> `1::payload`] svw_execution |> REWRITE_RULE [svw_query_response_exact]
Theorem svw_native_refusal =
  Q.INST [`out` |-> `[0]`] svw_execution |> REWRITE_RULE [svw_refusal_exact]

(* At a fixed query, shared bytes mean the same typed answer, even though
   Boolean and natural replies to different methods can have the same bytes. *)
Theorem svw_native_observations:
  svw_wf left /\ svw_wf right ==>
  ((!q. sdi_installed methods q ==>
    ?out. AppReturns (LIST_TYPE NUM (svw_packet left q)) svw_service_v (LIST_TYPE NUM out) /\
          AppReturns (LIST_TYPE NUM (svw_packet right q)) svw_service_v (LIST_TYPE NUM out)) <=>
   sdo_fields methods left right)
Proof
  strip_tac >> simp[svw_native_query,svw_answer_faithful,GSYM sdo_reads_exact] >>
  metis_tac[]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition svw_ast_def:
  svw_ast = ^(ml_progLib.get_prog program_state)
End
Theorem svw_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM svw_ast_def]
val env = List.nth (snd (strip_comb (concl svw_declarations)), 3);
Theorem svw_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «svw_service»)”
