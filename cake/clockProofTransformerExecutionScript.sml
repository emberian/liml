Theory clockProofTransformerExecution
Ancestors clockProofTransformer clockProofDegreeTranslation clockProofDegree
          circleTransport wordWorkerResult ml_translator exportEncoding list
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofDegreeTranslation";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate) [
  listTheory.LENGTH, listTheory.TAKE_def, listTheory.DROP_def, listTheory.NULL,
  cpt_step_def, cpt_scan_def, cpt_read_def, cpt_frame_def, cpt_run_def, cpt_compare_def
];

val _ = next_ml_names := ["cpt_execute"];
val execute_cert = translate cpt_execute_def;
val _ = if null (hyp execute_cert) andalso aconv (concl execute_cert)
    “(LIST_TYPE NUM --> LIST_TYPE NUM) cpt_execute cpt_execute_v”
  then () else raise Fail "clock proof transformer acquired a calling precondition";

Theorem cpt_execute_certificate = execute_cert
Theorem cpt_native_execution = MATCH_MP word_worker_exact execute_cert

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition cpt_ast_def:
  cpt_ast = ^(ml_progLib.get_prog state)
End
Theorem cpt_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM cpt_ast_def]
Theorem cpt_parser_roundtrip = Q.INST [`ds` |-> `cpt_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl cpt_declarations)), 3);
Theorem cpt_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «cpt_execute»)”
