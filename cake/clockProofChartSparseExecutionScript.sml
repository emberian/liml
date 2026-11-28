Theory clockProofChartSparseExecution
Ancestors clockProofChartSparseSearch clockProofChartSparseScan clockProofChartSparse clockProofChartExecution clockProofChartWire
          wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofChartExecution";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [listTheory.MAP, listTheory.APPEND, cps_preimages_def, cps_join_def, cps_support_def, cps_points_def,
                                    cps_offsets_def, cps_candidates_def, cps_scan_def,
                                    cps_first_def, cps_check_def];
val _ = next_ml_names := ["cps_execute"];
val execute_cert = translate cps_execute_def;
val _ = if null (hyp execute_cert) andalso aconv (concl execute_cert)
    “(LIST_TYPE NUM --> LIST_TYPE NUM) cps_execute cps_execute_v”
  then () else raise Fail "sparse chart equivalence acquired a calling precondition";

Theorem cps_execute_certificate = execute_cert
Theorem cps_native_execution = MATCH_MP word_worker_exact execute_cert
Theorem cps_previous_calls:
  opn <> 5 ==>
  (AppReturns (LIST_TYPE NUM (opn::args)) cps_execute_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::args)) cpc_execute_v (LIST_TYPE NUM out))
Proof simp[cps_native_execution,cpc_native_execution,cps_execute_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition cps_ast_def:
  cps_ast = ^(ml_progLib.get_prog state)
End
Theorem cps_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM cps_ast_def]
Theorem cps_parser_roundtrip = Q.INST [`ds` |-> `cps_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl cps_declarations)), 3);
Theorem cps_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «cps_execute»)”
