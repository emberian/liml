Theory presentedClockMergeExecution
Ancestors
  chartSafetyFramesTranslation presentedClockPartition presentedClockMerge
  presentedClockMergeFibers presentedClockMergeReport presentedClockMergeSupport
  presentedClockMergeSummary presentedClockMergeReadback presentedClockMergeWire wordWorkerResult
  ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyFramesTranslation";
val _ = use_full_type_names := false;

(* A missing ordinal keeps the original label and has no visible bit.
   The option traversal stops when the requested entry is reached. *)
Theorem pcm_label_lookup[local]:
  pcp_label reps x = case oEL x reps of NONE => x | SOME y => y
Proof simp[pcp_label_def,oEL_THM] >> rw[]
QED

Theorem pcm_seen_lookup[local]:
  pcmv_seen bs x = (oEL x bs = SOME 1)
Proof simp[pcmv_seen_def,oEL_THM] >> rw[]
QED

val _ = List.app (ignore o translate o REWRITE_RULE [GSYM rich_listTheory.COUNT_LIST_GENLIST]) [
  pcm_label_lookup, pcmv_points_def, pcmv_groups_def, pcm_seen_lookup,
  pcmv_visible_def, pcmv_hidden_def, pcmv_selection_def, pcmv_split_def,
  pcmv_scan_def, pcmv_mixed_def,
  pcm_point_def, pcm_value_def, pcmv_local_def, pcmv_tag_def,
  pcmv_put_paid_def, pcmv_put_records_def, pcmv_report_def,
  pcmv_labels_ok_def, pcmv_valid_def, pcmv_record_def, pcmv_records_def
];

val service_cert = translate pcmv_service_def;
val _ = if null (hyp service_cert) andalso aconv (concl service_cert)
  “(NUM --> NUM --> LIST_TYPE NUM --> LIST_TYPE NUM -->
    LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE NUM)
    pcmv_service pcmv_service_v”
  then () else raise Fail "merge service acquired a calling precondition";
Theorem pcm_service_certificate = service_cert

val _ = translate pcm_get_def;
val _ = next_ml_names := ["pcm_wire"];
val wire_cert = translate pcm_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
   “(LIST_TYPE NUM --> LIST_TYPE NUM) pcm_wire pcm_wire_v”
  then () else raise Fail "clock merge word checker acquired a calling precondition";

Theorem pcm_wire_execution = MATCH_MP word_worker_exact wire_cert

Theorem pcm_native_packet:
  AppReturns (LIST_TYPE NUM (pcm_packet mode d reps bs paid)) pcm_wire_v (LIST_TYPE NUM out) <=>
  pcmv_service mode d reps bs paid = out
Proof simp[pcm_wire_execution,pcm_wire_packet]
QED

Theorem pcm_native_reply:
  out <> [] ==>
  (AppReturns (LIST_TYPE NUM input) pcm_wire_v (LIST_TYPE NUM out) <=>
    (input = [0] /\ out = [38;1]) \/
    ?mode d reps bs paid. input = pcm_packet mode d reps bs paid /\
                           pcmv_service mode d reps bs paid = out)
Proof simp[pcm_wire_execution,pcm_wire_result]
QED

Theorem pcm_native_strict =
  Q.INST [`out` |-> `[2;c;yes;no]`] pcm_native_packet
  |> REWRITE_RULE [pcmv_strict_failure]

Theorem pcm_native_summary =
  Q.INST [`out` |-> `pcmv_report records`] pcm_native_packet
  |> REWRITE_RULE [pcmv_service_report]

Theorem pcm_native_report_readback:
  AppReturns (LIST_TYPE NUM (pcm_packet mode d reps bs paid)) pcm_wire_v
    (LIST_TYPE NUM out) ==>
  (pcmv_read_report out = SOME records <=>
   pcmv_valid mode d reps bs paid /\ (mode <> 2 \/ pcmv_mixed bs reps = NONE) /\
   records = pcmv_records mode reps bs paid)
Proof simp[pcm_native_packet,pcmv_read_report_exact] >> metis_tac[pcmv_service_report]
QED

(* For valid requests at a common view that has a report, the same native
   reply retains exactly the ordered payments to each selected class. *)
Triviality pcm_common_output:
  (?out. a = out /\ b = out) <=> a = b
Proof metis_tac[]
QED

Theorem pcm_native_same_view:
  pcmv_valid mode d reps bs paid /\ pcmv_valid mode d' reps bs other /\
  (mode <> 2 \/ pcmv_mixed bs reps = NONE) ==>
  ((?out.
     AppReturns (LIST_TYPE NUM (pcm_packet mode d reps bs paid)) pcm_wire_v (LIST_TYPE NUM out) /\
     AppReturns (LIST_TYPE NUM (pcm_packet mode d' reps bs other)) pcm_wire_v (LIST_TYPE NUM out)) <=>
   !c. MEM c (pcmv_groups reps) /\ pcmv_selected mode reps bs c ==>
       pcmv_local reps c paid = pcmv_local reps c other)
Proof
  strip_tac >> pure_rewrite_tac[pcm_native_packet,pcm_common_output] >>
  irule pcmv_frustum_readback >> simp[]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition pcm_ast_def:
  pcm_ast = ^(ml_progLib.get_prog program_state)
End
Theorem pcm_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM pcm_ast_def]
Theorem pcm_parser_roundtrip = Q.INST [`ds` |-> `pcm_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl pcm_declarations)), 3);
Theorem pcm_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «pcm_wire»)”
