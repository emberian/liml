Theory observationPlanCoreTranslation
Ancestors chartSafetyFramesTranslation observationPlanCheck observationPlanNodeCodec
          arithmetic list option ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyFramesTranslation";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate) [
  optionTheory.OPTION_MAP_DEF, optionTheory.IS_SOME_DEF,
  opp_get_node_def, opp_put_node_def, opp_get_nodes_def, opp_put_nodes_def
];

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  op_bit_def, op_shape_def, op_prepend_def, op_walk_def, op_run_def,
  op_increasing_def, op_leaf_ok_def, op_collect_def, op_rows_for_def,
  op_groups_def, op_pairs_def, op_report_partial_def, op_report_def, op_check_def
];

(* Check the generated closures at their unrestricted calling types. This
   includes malformed packets, out-of-bounds roots and absent sample rows. *)
val plan_rows = “LIST_TYPE (LIST_TYPE NUM)”;
val plan_nodes = “LIST_TYPE OP_NODE_TYPE”;
val plan_report = “OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM))”;
val plan_trace = “OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM BOOL)))”;
fun total spec cert =
  if null (hyp cert) andalso aconv (concl cert) spec then cert
  else (print_thm cert; raise Fail "plan closure acquired a calling precondition");

Theorem opp_get_nodes_certificate = total
  “(LIST_TYPE NUM --> OPTION_TYPE (PAIR_TYPE ^plan_nodes (LIST_TYPE NUM)))
     opp_get_nodes opp_get_nodes_v” (fetch "-" "opp_get_nodes_v_thm")
Theorem opp_put_nodes_certificate = total
  “(^plan_nodes --> LIST_TYPE NUM) opp_put_nodes opp_put_nodes_v”
  (fetch "-" "opp_put_nodes_v_thm")
Theorem op_run_certificate = total
  “(^plan_nodes --> NUM --> NUM --> ^plan_trace) op_run op_run_v”
  (fetch "-" "op_run_v_thm")
Theorem op_partial_certificate = total
  “(NUM --> ^plan_rows --> LIST_TYPE NUM --> ^plan_nodes --> NUM --> NUM --> ^plan_report)
     op_report_partial op_report_partial_v” (fetch "-" "op_report_partial_v_thm")
Theorem op_report_certificate = total
  “(NUM --> ^plan_rows --> ^plan_nodes --> NUM --> NUM --> ^plan_report)
     op_report op_report_v” (fetch "-" "op_report_v_thm")
Theorem op_check_certificate = total
  “(NUM --> ^plan_rows --> ^plan_nodes --> NUM --> NUM --> BOOL) op_check op_check_v”
  (fetch "-" "op_check_v_thm")
