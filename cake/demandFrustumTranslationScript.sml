Theory demandFrustumTranslation
Ancestors demandFrustumSearchTranslation demandFrustumWire demandFrustumPartition demandFrustum
          generativeDemandTranslation wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "demandFrustumSearchTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
  [dcp_find_def, dcp_groups_def, dcp_plan_def, gdv_get_mode_def, gdv_get_pair_def, gdv_get_batch_def,
   gdv_cull_def];
val _ = next_ml_names := ["gdv_wire"];
val cert = translate gdv_wire_def;
Theorem gdv_returns_exact = MATCH_MP word_worker_exact cert

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gdv_ast_def:
  gdv_ast = ^(ml_progLib.get_prog state)
End
Theorem gdv_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gdv_ast_def]
Theorem gdv_parse_roundtrip = Q.INST [`ds` |-> `gdv_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gdv_declarations)), 3);
Theorem gdv_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gdv_wire»)”
