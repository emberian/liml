Theory conversionFunctionCheckTranslate
Ancestors
  conversionFunctionEvalTranslate conversionFunctionValue conversionFunctionPackageTyping
  conversionFunctionLink conversionFunctionLinkSyntax conversionFunction ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "conversionFunctionEvalTranslate";
val _ = use_full_type_names := false;

(* These checks inspect the decoded syntax and every closure in its lexical
   environment. An open body or an out-of-range captured address is an
   ordinary negative result for the generated CakeML code. *)
val _ = List.app (ignore o translate) [
  fc_infer_def, fc_value_type_def, cfl_valid_def, cfl_scoped_def,
  fcp_term_ok_def, fcp_value_ok_def
];

(* State the complete input and output representations. In particular, none
   of these closures needs well-typed syntax or a valid slot as a premise. *)
Theorem fcp_checker_certificates:
  (LIST_TYPE FC_TY_TYPE --> FC_TERM_TYPE a --> OPTION_TYPE FC_TY_TYPE)
    fc_infer fc_infer_v /\
  (FC_VALUE_TYPE a --> OPTION_TYPE FC_TY_TYPE) fc_value_type fc_value_type_v /\
  (LIST_TYPE (FC_VALUE_TYPE a) --> OPTION_TYPE (LIST_TYPE FC_TY_TYPE))
    fc_value_types fc_value_types_v /\
  (NUM --> CF_REF_TYPE --> BOOL) cfl_valid cfl_valid_v /\
  (NUM --> CF_TREE_TYPE a --> BOOL) cfl_scoped cfl_scoped_v /\
  (NUM --> FC_TERM_TYPE a --> BOOL) fcp_term_ok fcp_term_ok_v /\
  (NUM --> FC_VALUE_TYPE a --> BOOL) fcp_value_ok fcp_value_ok_v /\
  (NUM --> LIST_TYPE (FC_VALUE_TYPE a) --> BOOL) fcp_env_ok fcp_env_ok_v
Proof
  rpt conj_tac >>
  FIRST (map (MATCH_ACCEPT_TAC o theorem)
    ["fc_infer_v_thm","fc_value_type_v_thm","fc_value_types_v_thm",
     "cfl_valid_v_thm","cfl_scoped_v_thm","fcp_term_ok_v_thm",
     "fcp_value_ok_v_thm","fcp_env_ok_v_thm"])
QED
