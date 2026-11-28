Theory clockProofChartEqualityExecution
Ancestors clockProofChartEquality clockProofChartExecution clockProofChartWire
          wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofChartExecution";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [cpe_cut_def, cpe_search_def, cpe_check_def];
val _ = next_ml_names := ["cpe_execute"];
val execute_cert = translate cpe_execute_def;
val _ = if null (hyp execute_cert) andalso aconv (concl execute_cert)
    “(LIST_TYPE NUM --> LIST_TYPE NUM) cpe_execute cpe_execute_v”
  then () else raise Fail "chart equivalence acquired a calling precondition";

Theorem cpe_execute_certificate = execute_cert
Theorem cpe_native_execution = MATCH_MP word_worker_exact execute_cert
Theorem cpe_previous_calls:
  opn <> 5 ==>
  (AppReturns (LIST_TYPE NUM (opn::args)) cpe_execute_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::args)) cpc_execute_v (LIST_TYPE NUM out))
Proof simp[cpe_native_execution,cpc_native_execution,cpe_execute_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition cpe_ast_def:
  cpe_ast = ^(ml_progLib.get_prog state)
End
Theorem cpe_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM cpe_ast_def]
Theorem cpe_parser_roundtrip = Q.INST [`ds` |-> `cpe_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl cpe_declarations)), 3);
Theorem cpe_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «cpe_execute»)”
