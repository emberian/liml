Theory conversionFunctionCodecTranslate
Ancestors
  conversionFunctionCheckTranslate conversionFunctionCodec
  conversionFunctionDecodeSyntax conversionFunctionDecode conversionScriptRows
  conversionFunctionLinkSyntax conversionFunction list option
Libs
  preamble ml_translatorLib

val _ = translation_extends "conversionFunctionCheckTranslate";
val _ = use_full_type_names := false;

(* The script packet and function package name the same newest-first
   phase numbering. Share the primitives already translated for packets. *)
Triviality fcw_phase_encoder:
  cfl_index = csw_phase_num
Proof simp[FUN_EQ_THM] >> Cases >> simp[csw_phase_num_def]
QED

Triviality fcw_phase_decoder:
  cfl_phase = csw_phase
Proof simp[FUN_EQ_THM] >> Cases >> simp[csw_phase_def]
QED

val direct_cases = SIMP_RULE bool_ss [optionTheory.OPTION_BIND_eq_case];

val syntax_certificates = map translate [
  csw_get_list_def, optionTheory.OPTION_MAP2_THM,
  fcw_node_def, fcw_rows_def, fcw_read_node_def,
  fcw_ty_def, PURE_REWRITE_RULE [fcw_phase_encoder] fcw_ref_def,
  fcw_tree_def, fcw_term_def, fcw_value_def, fcw_package_def,
  PURE_REWRITE_RULE [fcw_phase_decoder] fcw_get_ref_def,
  fcw_get_ty_def, direct_cases fcw_get_tree_def, direct_cases fcw_get_term_def
];

(* The translator's recursion rule refers to a complete call. Materialize
   that call in the higher-order list reader for a captured environment. *)
Triviality fcw_child_reader:
  csw_get_list (fcw_value_at k) rows =
  csw_get_list (λw. fcw_value_at k w) rows
Proof REWRITE_TAC[ETA_THM]
QED

val decoder_certificates = map translate [
  PURE_ONCE_REWRITE_RULE [fcw_child_reader] (direct_cases fcw_value_at_def),
  fcw_get_value_def, fcw_get_package_def
];

val _ = List.app (fn cert =>
  if null (hyp cert) andalso
     not (can (find_term (can (match_term “PRECONDITION”))) (concl cert))
  then () else raise Fail "function codec requires a calling precondition")
  (syntax_certificates @ decoder_certificates);
