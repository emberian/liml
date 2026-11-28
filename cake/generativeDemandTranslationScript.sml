Theory generativeDemandTranslation
Ancestors generativeFrameRosterTranslation generativeDemandWire generativeDemandCut
          generativeDemand generativeDemandSyntax generativeDemandCodec
          wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "generativeFrameRosterTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
  [optionTheory.IS_SOME_DEF, optionTheory.OPTION_MAP_DEF, gd_get_label_def, gd_get_operand_def,
   gd_get_head_def, gd_read_def, gd_get_tree_def, gd_warrant_def, gd_slot_ok_def, gd_select_def,
   gd_supply_def, gd_enter_def, gd_check_def, gd_issue_def, gd_route_def, gd_start_def, gd_step_def,
   gd_replay_def, gd_observe_def, gd_required_def, gd_transcript_def, gdw_get_image_def, gdw_put_image_def,
   gdw_run_def, gdw_append_def, gdw_pending_def, gdw_emit_def, gdw_restore_def, gdw_debts_def];
val _ = next_ml_names := ["gdw_wire"];
val cert = translate gdw_wire_def;
Theorem gdw_returns_exact = MATCH_MP word_worker_exact cert

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gdw_ast_def:
  gdw_ast = ^(ml_progLib.get_prog state)
End
Theorem gdw_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gdw_ast_def]
Theorem gdw_parse_roundtrip = Q.INST [`ds` |-> `gdw_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gdw_declarations)), 3);
Theorem gdw_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gdw_wire»)”
