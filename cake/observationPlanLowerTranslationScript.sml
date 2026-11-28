Theory observationPlanLowerTranslation
Ancestors observationPlanCoreTranslation observationPlanLower sectionRouteStrategy
          ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "observationPlanCoreTranslation";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  srs_part_def, srs_split_def, opl_row_def, opl_terminal_def, opl_allowed_def,
  opl_node_ok_def, opl_at_def, opl_refute_def
];

(* These entry points are the same lower-bound predicates used by the
   minimax theorem. Both ML closures accept arbitrary natural-number lists. *)
val word_ranks = INST_TYPE [alpha |-> ``:num``];
val partial_cert = translate (word_ranks opl_check_partial_def);
val _ = if null (hyp partial_cert) andalso aconv (concl partial_cert)
  “(NUM --> LIST_TYPE (LIST_TYPE NUM) --> LIST_TYPE NUM --> NUM -->
    LIST_TYPE (LIST_TYPE NUM) --> BOOL) opl_check_partial opl_check_partial_v”
  then () else raise Fail "partial-domain lower checker acquired a precondition";
Theorem opl_partial_certificate = partial_cert

val full_cert = translate (word_ranks opl_check_def);
val _ = if null (hyp full_cert) andalso aconv (concl full_cert)
  “(NUM --> LIST_TYPE (LIST_TYPE NUM) --> NUM -->
    LIST_TYPE (LIST_TYPE NUM) --> BOOL) opl_check opl_check_v”
  then () else raise Fail "full-domain lower checker acquired a precondition";
Theorem opl_full_certificate = full_cert
