Theory clockProofChartExecution
Ancestors clockProofChartClosure clockProofChartWire clockProofChart clockProofTransformerExecution
          clockProofDegreeTranslation clockProofDegree wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "clockProofChartClosure";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [
  cpc_prefix_def, cpc_pair_def, cpc_parse_def, cpc_read_def, cpc_frame_def,
  cpc_compare_def, cpc_key_def
];
(* Computing the Euclidean residue of a negative winding subtracts a
   remainder from its strictly positive modulus. This range fact removes
   the translator's natural-subtraction side condition. *)
Theorem cpc_key_total:
  !m z. cpc_key_side m z
Proof
  rw[DB.fetch "-" "cpc_key_side_def"] >> `0<m` by decide_tac >>
  metis_tac[DIVISION,LESS_IMP_LESS_OR_EQ]
QED
val _ = update_precondition cpc_key_total;
val _ = translate cpc_descent_def;
val _ = next_ml_names := ["cpc_execute"];
val execute_cert = translate cpc_execute_def;
val _ = if null (hyp execute_cert) andalso aconv (concl execute_cert)
    “(LIST_TYPE NUM --> LIST_TYPE NUM) cpc_execute cpc_execute_v”
  then () else raise Fail "clock chart wire acquired a calling precondition";

Theorem cpc_execute_certificate = execute_cert
Theorem cpc_native_execution = MATCH_MP word_worker_exact execute_cert

(* Installation of chart operations is a conservative wire extension for
   the original handshake, uniform evaluation and uniform comparisons. *)
Theorem cpc_uniform_abi:
  opn < 2 ==>
  (AppReturns (LIST_TYPE NUM (opn::args)) cpc_execute_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::args)) cpt_execute_v (LIST_TYPE NUM out))
Proof
  strip_tac >> `opn <> 2 /\ opn <> 3 /\ opn <> 4` by decide_tac >>
  simp[cpc_native_execution,cpt_native_execution,cpc_execute_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition cpc_ast_def:
  cpc_ast = ^(ml_progLib.get_prog state)
End
Theorem cpc_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM cpc_ast_def]
Theorem cpc_parser_roundtrip = Q.INST [`ds` |-> `cpc_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl cpc_declarations)), 3);
Theorem cpc_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «cpc_execute»)”
