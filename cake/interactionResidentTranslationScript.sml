Theory interactionResidentTranslation
Ancestors interactionResidentCoreTranslation interactionResidentCodec interactionResidentWords
          interactionResidentParts interactionResidentReplayWire interactionResidentReplay
          interactionResidentProtocol interactionResidentProtocolCodec
          exportEncoding ml_translator list
Libs preamble ml_translatorLib

(* One worker compiles, observes, steps and replays residents, and checks
   their finite simulation certificates against the encoded public protocol. *)
val _ = translation_extends "interactionResidentCoreTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [
  listTheory.NULL, ird_word_def, iwr_word_def, ird_pair_def, iwr_pair_def,
  ird_many_def, ird_list_def, iwr_list_def,
  ird_bit_def, iwr_bit_def, ird_wrap_def,
  ird_port_def, iwr_port_def, ird_node_def, iwr_node_def, ird_view_def, iwr_view_def,
  ird_msg_def, iwr_msg_def, ird_code_def, iwr_code_def, ird_wire_def, iwr_wire_def,
  ird_stack_def, iwr_stack_def, rrc_entry_def, rrc_load_def,
  rrc_show_def, rrc_step_def, rrc_join_def, rrc_whole_def, rrc_wire_def,
  rrt_check_def, rrt_drive_def, rrt_fits_def, rrt_scan_def, rrt_start_def,
  rrt_replay_def, REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] rrt_audit_def,
  rrx_approved_def, rrx_reason_def, rrx_result_def,
  rrx_replay_words_def, rrx_audit_words_def,
  rrp_select_def, rrp_arms_def,
  REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] rrp_edges_def,
  rrp_row_def, rrp_check_def, REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] rrp_cert_def,
  rrpc_less_def, rrpc_ordered_def, rrpc_sized_def, rrpc_good_def, rrpc_valid_def,
  rrpc_get_choice_def, rrpc_get_def, rrpc_get_cert_def, rrx_cert_result_def, rrx_cert_words_def
];
val _ = next_ml_names := ["rrx_wire"];
val wire_cert = translate rrx_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
             “(LIST_TYPE NUM --> LIST_TYPE NUM) rrx_wire rrx_wire_v” then ()
        else raise Fail "resident word-list closure acquired a precondition";
Theorem rrx_wire_returns:
  AppReturns (LIST_TYPE NUM input) rrx_wire_v (LIST_TYPE NUM (rrx_wire input))
Proof
  simp[BETA_RULE (REWRITE_RULE [Arrow_def] wire_cert)]
QED

val kernel_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val kernel_ast = ml_progLib.get_prog kernel_state;
Definition rrx_ast_def:
  rrx_ast = ^kernel_ast
End
Theorem rrx_declarations =
  ml_progLib.get_Decls_thm kernel_state |> PURE_REWRITE_RULE [GSYM rrx_ast_def]
Theorem rrx_parse_roundtrip = Q.INST [`ds` |-> `rrx_ast`] serialize_kernel_roundtrip

val worker_env = List.nth (snd (strip_comb (concl rrx_declarations)), 3);
Theorem rrx_lookup = ml_progLib.nsLookup_conv “nsLookup ^worker_env.v (Short «rrx_wire»)”
