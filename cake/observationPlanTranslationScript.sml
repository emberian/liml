Theory observationPlanTranslation
Ancestors observationPlanLowerTranslation observationPlanWire observationPlanFrames
          observationPlanNodeCodec observationPlanCheck observationPlanLower
          interactionResidentParts interactionResidentWords wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "observationPlanLowerTranslation";
val _ = use_full_type_names := false;

(* One word-list entry dispatches to the translated upper checker, lower
   certificate adjudicator, and actual evaluator on the same decoded DAG. *)
Definition opp_wire_def:
  opp_wire input = opp_dispatch opl_check opl_check_partial input
End

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  opp_get_rows_def, opp_get_upper_def, opp_get_partial_def, opp_get_lower_def,
  opp_get_partial_lower_def, opp_request_def, opp_report_def, opp_trace_def,
  opp_upper_def, opp_partial_def, opp_world_def, opp_partial_world_def, opp_bound_def,
  opp_partial_bound_def, opp_dispatch_def
];

val _ = next_ml_names := ["opp_wire"];
val wire_cert = translate opp_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
              “(LIST_TYPE NUM --> LIST_TYPE NUM) opp_wire opp_wire_v”
        then () else raise Fail "observation plan worker acquired a calling precondition";

Theorem opp_returns_exact = MATCH_MP word_worker_exact wire_cert

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition opp_ast_def:
  opp_ast = ^(ml_progLib.get_prog program_state)
End
Theorem opp_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM opp_ast_def]
Theorem opp_parse_roundtrip = Q.INST [`ds` |-> `opp_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl opp_declarations)), 3);
Theorem opp_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «opp_wire»)”
