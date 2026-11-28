Theory clockProofChartCoverExecution
Ancestors clockProofChartCover clockProofChartSparseExecution clockProofChartSparseSearch
          wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofChartSparseExecution";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [cpv_mul_def, cpv_points_def, cpv_first_def, cpv_check_def];
val _ = next_ml_names := ["cpv_execute"];
val execute_cert = translate cpv_execute_def;
val _ = if null (hyp execute_cert) andalso aconv (concl execute_cert)
    “(LIST_TYPE NUM --> LIST_TYPE NUM) cpv_execute cpv_execute_v”
  then () else raise Fail "chart cover check acquired a calling precondition";

Theorem cpv_execute_certificate = execute_cert
Theorem cpv_native_execution = MATCH_MP word_worker_exact execute_cert
Theorem cpv_previous_calls:
  opn <> 6 ==>
  (AppReturns (LIST_TYPE NUM (opn::args)) cpv_execute_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::args)) cps_execute_v (LIST_TYPE NUM out))
Proof simp[cpv_native_execution,cps_native_execution,cpv_execute_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition cpv_ast_def:
  cpv_ast = ^(ml_progLib.get_prog state)
End
Theorem cpv_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM cpv_ast_def]
Theorem cpv_parser_roundtrip = Q.INST [`ds` |-> `cpv_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl cpv_declarations)), 3);
Theorem cpv_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «cpv_execute»)”
