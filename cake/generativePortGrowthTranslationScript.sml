Theory generativePortGrowthTranslation
Ancestors demandFrustumTranslation demandFrustumWire generativePortGrowthWire
          generativePortGrowthFrame generativePortGrowth chartSafetyArena
          generativeFrameWire generativeFrame indexedLists rich_list
          wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "demandFrustumTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
 [listTheory.NULL, listTheory.ALL_DISTINCT, rich_listTheory.COUNT_LIST_AUX_def, rich_listTheory.COUNT_LIST_compute,
  indexedListsTheory.findi_def, cg_nth_def, cg_perm_ok_def,
  gpg_valid_def, gpg_map_def, gpg_embed_def, gpg_send_def, gpg_pull_def,
  gpg_origin_def];
Theorem gpg_origin_total:
  !inj big t. gpg_origin_side inj big t
Proof gen_tac >> Cases >> simp[DB.fetch "-" "gpg_origin_side_def"]
QED
val _ = update_precondition gpg_origin_total;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
 [gpg_slot_def, gpg_action_def, gpg_plan_def, gpg_ready_def,
  gpg_ports_def, gpg_projection_def, gpg_result_def, gpg_run_def,
  gpg_get_chart_def, gpg_put_chart_def, gpg_stamp_def, gpg_offer_def, gpg_deliver_def,
  gpg_wire_def];

Definition gpg_service_def:
  gpg_service (9::words) = gpg_wire words /\
  gpg_service other = gdv_wire other
End
val _ = next_ml_names := ["gpg_service"];
val cert = translate gpg_service_def;
Theorem gpg_returns_exact = MATCH_MP word_worker_exact cert

Theorem gpg_native_exact:
  AppReturns (LIST_TYPE NUM (9::words)) gpg_service_v (LIST_TYPE NUM (gpg_wire words))
Proof simp[gpg_returns_exact,gpg_service_def]
QED
Theorem gpg_previous_exact:
  op <> 9 ==> gpg_service (op::words) = gdv_wire (op::words)
Proof rw[gpg_service_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gpg_ast_def:
  gpg_ast = ^(ml_progLib.get_prog state)
End
Theorem gpg_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gpg_ast_def]
Theorem gpg_parse_roundtrip = Q.INST [`ds` |-> `gpg_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gpg_declarations)), 3);
Theorem gpg_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gpg_service»)”
