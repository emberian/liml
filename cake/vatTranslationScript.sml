Theory vatTranslation
Ancestors
  liveVat vatTurns vatProgram residentExpr residentExecution vatWire openImageCursor requestKeyNormal std_prelude exportEncoding
Libs
  preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

(* CakeML has first-class functions. Materialize the two arithmetic primitives
   used as functions during binder lifting and free-variable enumeration. *)
val succ_fun = prove (“SUC = (λn. n + 1)”, simp[FUN_EQ_THM,arithmeticTheory.ADD1]);
val lift_eqs = map (fn opn => AP_TERM opn succ_fun) [“rc_ren”, “rc_tren”];
val pred_fun = prove (“PRE = (λn. if n < 1 then 0 else n - 1)”,
  simp[FUN_EQ_THM] >> Cases >> simp[]);

(* Use the actual defining equations, including the validator and the
   destination's once-only gate. Each translation creates a closure theorem. *)
val _ = map translate [
  ml_translatorTheory.MEMBER_def, optionTheory.OPTION_MAP_DEF, optionTheory.IS_SOME_DEF,
  listTheory.FILTER, listTheory.MAP, listTheory.APPEND, listTheory.LENGTH,
  liveVatTheory.flip_side_def, liveVatTheory.opposite_def, liveVatTheory.pull_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] liveVatTheory.healthy_def), liveVatTheory.anchor_def, liveVatTheory.tip_def,
  liveVatTheory.walk_def, liveVatTheory.checks_def, liveVatTheory.issue_def,
  liveVatTheory.first_slot_def, liveVatTheory.execute_def, liveVatTheory.restore_def,
  liveVatTheory.candidates_def, vatTurnsTheory.try_settle_def,
  vatProgramTheory.depth_step_def, vatProgramTheory.stack_check_def,
  vatProgramTheory.program_valid_def, vatProgramTheory.stack_step_def,
  vatProgramTheory.run_stack_def, vatProgramTheory.run_program_def,
  vatWireTheory.event_code_def, vatWireTheory.addr_code_def,
  vatWireTheory.read_event_def, vatWireTheory.read_addr_def,
  vatWireTheory.read_image_def, vatWireTheory.read_codes_def,
  vatWireTheory.cut_field_def, vatWireTheory.encode_receipt_def,
  vatWireTheory.do_issue_def, vatWireTheory.read_delivery_def,
  vatWireTheory.encode_result_def, vatWireTheory.do_settle_def,
  vatWireTheory.settle_program_def, vatWireTheory.do_program_def,
  residentExprTheory.row_matches_def, residentExprTheory.admit_row_def,
  residentExprTheory.safe_index_def, residentExprTheory.read_field_def,
  residentExprTheory.expr_step_def, residentExprTheory.expr_run_def,
  residentExprTheory.eval_expr_def,
  vatWireTheory.image_wire_def, vatWireTheory.split_prefix_def,
  vatWireTheory.read_rows_def, vatWireTheory.do_admit_row_def,
  vatWireTheory.do_eval_expr_def,
  natFramesTheory.take_fields_def, natFramesTheory.take_rows_def, natFramesTheory.take_pairs_def,
  foliationClockTheory.rank_of_def, foliationClockTheory.unique_clock_def,
  foliationClockTheory.edge_increases_def, foliationClockTheory.edges_increase_def,
  foliationClockTheory.valid_clock_def, foliationClockTheory.clock_cut_def,
  fiberEvidenceTheory.matches_demand_def, fiberEvidenceTheory.demand_supported_def,
  fiberEvidenceTheory.demand_mask_def, regraftGuardTheory.regraft_decision_def,
  listTheory.EVERY_DEF, listTheory.FLAT,
  observerRepairTheory.catalog_id_def, observerRepairTheory.catalog_group_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] observerRepairTheory.catalog_ok_def),
  observerRepairTheory.rank_selected_def, observerRepairTheory.selected_row_def,
  observerRepairTheory.view_members_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] clockClassTheory.anchor_class_def),
  clockClassTheory.clock_class_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] commonWitnessTheory.common_value_def),
  commonWitnessTheory.common_decision_def, witnessFramesTheory.take_cases_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] witnessTransportTheory.transport_mask_def),
  vatWireTheory.do_clock_def, vatWireTheory.read_evidence_def, vatWireTheory.do_fiber_def,
  vatWireTheory.do_regraft_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] vatWireTheory.mask_ready_def),
  vatWireTheory.do_settlement_def, vatWireTheory.do_projection_def, vatWireTheory.do_view_members_def,
  vatWireTheory.do_common_witness_def, vatWireTheory.do_clock_class_def,
  vatWireTheory.do_transport_def,
  residentCalculusTheory.rc_cons_def, residentCalculusTheory.rc_up_def,
  residentCalculusTheory.rc_ren_def, (PURE_REWRITE_RULE lift_eqs residentCalculusTheory.rc_lift_def),
  residentCalculusTheory.rc_sub_def, residentCalculusTheory.rc_tsub_def,
  residentCalculusTheory.rc_tren_def, residentCalculusTheory.rc_one_def,
  (PURE_REWRITE_RULE lift_eqs residentCalculusTheory.rc_lookup_def),
  residentCheckerTheory.rc_infer_def, residentCheckerTheory.rc_type_check_def,
  residentCheckerTheory.rc_context_check_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] residentCheckerTheory.rc_admits_def),
  residentCheckerTheory.rc_decide_def, residentCheckerTheory.rc_list_sub_def,
  residentCheckerTheory.rc_check_args_def, residentCheckerTheory.rc_inst_check_def,
  calculusFramesTheory.rc_unpack_def, calculusFramesTheory.rc_context_of_def,
  calculusWireTheory.rc_read_facts_def, calculusWireTheory.rc_read_types_def,
  calculusWireTheory.rc_read_terms_def, calculusWireTheory.rc_answer_def,
  calculusWireTheory.rc_check_wire_with_def, calculusWireTheory.rc_check_wire_def,
  calculusWireTheory.rc_inst_wire_with_def, calculusWireTheory.rc_inst_answer_def,
  calculusWireTheory.rc_inst_wire_def, residentCalculusTheory.rc_eval_def,
  residentCheckerTheory.rc_run_inst_def, optionTheory.OPTION_BIND_def,
  residentConversionTheory.cv_zero_def, residentConversionTheory.cv_basis_def,
  (PURE_REWRITE_RULE [pred_fun] residentConversionTheory.cv_support_def), residentConversionTheory.cv_index_equal_def,
  residentConversionTheory.cv_type_equal_def, residentConvertedTypingTheory.cv_infer_def,
  residentConvertedTypingTheory.cv_wft_def, residentConvertedTypingTheory.cv_wfctx_def,
  residentConvertedTypingTheory.cv_decide_def,
  requestKeyNormalTheory.rq_key_coords_def, requestKeyNormalTheory.rq_key_nf_def,
  transportHolonomyTheory.odd_swaps_def, requestTransportTheory.rq_bit_def,
  requestTransportTheory.rq_port_def, requestTransportTheory.rq_clock_code_def,
  requestTransportTheory.rq_env_def, requestTransportTheory.rq_context_def,
  (* Compare canonical coordinate vectors at the shared ambient width. Each
     free variable has one coordinate regardless of its multiplicity in the
     reified affine expression. Type conversion retains its support-based check. *)
  requestTransportTheory.rq_supported_def, requestKeyNormalTheory.rq_run_normal_eq,
  requestTicketActionTheory.rq_flip_ticket_def
];

(* The low-bit toggle subtracts a remainder from one. Its natural-number
   subtraction therefore always meets the translator's integer guard. *)
Theorem rq_flip_ticket_total:
  !t. rq_flip_ticket_side t
Proof
  rw[DB.fetch "-" "rq_flip_ticket_side_def"] >> `t MOD 2 < 2` by simp[] >> decide_tac
QED
val _ = update_precondition rq_flip_ticket_total;

val _ = map translate [
  requestTicketActionTheory.rq_ticket_move_def,
  requestTicketMoveTheory.rq_move_normal_eq,
  requestConversionWireTheory.rq_bool_def, requestConversionWireTheory.rq_read_bits_def,
  requestConversionWireTheory.rq_parse_def, requestConversionWireTheory.rq_wire_with_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] listTheory.ALL_DISTINCT),
  alistTheory.ALOOKUP_def, listTheory.NULL,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] requestGrowthCoverTheory.rg_shape_def),
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] requestGrowthCoverTheory.rg_missing_def),
  requestGrowthSeamTheory.rg_body_ok_def, requestGrowthSeamTheory.rg_seam_ok_def,
  requestGrowthTheory.rg_keys_def, requestGrowthTheory.rg_agrees_def,
  requestGrowthTheory.rg_first_bad_def, requestGrowthTheory.rg_plan_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] requestGrowthTheory.rg_fresh_def),
  requestGrowthTheory.rg_resume_def, requestGrowthTheory.rg_run_def,
  requestGrowthWireTheory.rg_read_row_def, requestGrowthWireTheory.rg_read_rows_def,
  requestGrowthWireTheory.rg_read_context_def, requestGrowthWireTheory.rg_parse_def,
  requestGrowthWireTheory.rg_wire_with_def,
  uniformStrategyTheory.us_put_def, uniformStrategyTheory.us_consistent_def,
  strategySearchTheory.ss_search_def, strategySearchTheory.ss_solve_def, strategySearchTheory.ss_extend_def,
  natFramesTheory.pack_pairs_def, strategyWireTheory.us_unpack_def,
  strategyWireTheory.us_parse_def, strategyWireTheory.us_result_def,
  strategyWireTheory.us_wire_with_def, strategyWireTheory.us_extension_parse_def,
  strategyWireTheory.us_extend_wire_with_def,
  strategyAdmissionTheory.sa_covers_def, strategyAdmissionTheory.sa_max_def,
  strategyAdmissionTheory.sa_default_def, strategyAdmissionTheory.sa_admit_def,
  vatWireTheory.do_policy_admission_def,
  listTheory.FOLDL, openImageTheory.oi_fetch_def, openImageTheory.oi_next_def,
  openImageTheory.oi_advance_def, openImageTheory.oi_clock_def, openImageTheory.oi_last_def,
  openImageTheory.oi_eval_def, openImageTheory.oi_node_ok_def, openImageTheory.oi_image_ok_def,
  openImageTheory.oi_load_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] openImageTheory.oi_step_def),
  listTheory.REV_DEF, openImageCursorTheory.oi_history_def, openImageCursorTheory.oi_finish_def,
  openImageCursorTheory.oi_drive_rev_def, openImageCursorTheory.oi_drive_fast_def,
  (REWRITE_RULE [openImageCursorTheory.oi_drive_fast_eq] openImageTheory.oi_run_def),
  capsuleWordsTheory.oi_read_ins_def, capsuleWordsTheory.oi_read_event_def,
  capsuleWordsTheory.oi_read_rows_def, capsuleWordsTheory.oi_read_block_def,
  capsuleWordsTheory.oi_read_grants_def, capsuleWordsTheory.oi_parse_def,
  capsuleWordsTheory.oi_write_event_def, capsuleWordsTheory.oi_pack_events_def,
  capsuleResultTheory.oi_result_def, capsuleResultTheory.oi_wire_def,
  listTheory.TAKE_def, listTheory.DROP_def,
  dependentFrameKeyTheory.df_values_def, dependentFrameKeyTheory.df_prefix_def,
  dependentFrameKeyTheory.df_cut_def, dependentFrameKeyTheory.df_range_eq_def,
  (REWRITE_RULE [GSYM listTheory.LENGTH_DROP] dependentFrameKeyTheory.df_suffix_def),
  residentReductionTheory.rc_facts_def, presentationAdmissionTheory.pa_tyfacts_def,
  presentationAdmissionTheory.pa_ctxfacts_def, presentationAdmissionTheory.pa_manifest_def,
  dependentFrameDemandTheory.df_term_facts_def, dependentFrameDemandTheory.df_type_facts_def,
  dependentFrameDemandTheory.df_judgment_facts_def, dependentFrameDemandTheory.df_shape_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] listTheory.nub_def),
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] dependentFrameDemandTheory.df_missing_def),
  (REWRITE_RULE [combinTheory.o_DEF] dependentFrameDemandTheory.df_request_facts_def),
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] requestGrowthQuotientTheory.rg_incident_def),
  dependentFrameBranchTheory.df_lookup_def,
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] dependentFrameBranchTheory.df_rows_def),
  dependentFrameBranchTheory.df_select_def,
  dependentFrameWarrantTheory.df_offer_def, dependentFrameWarrantTheory.df_warrant_facts_def,
  dependentFrameWarrantTheory.df_reply_facts_def, dependentFrameWarrantTheory.df_value_def,
  dependentFrameTheory.df_required_def, dependentFrameTheory.df_facts_report_def,
  dependentFrameTheory.df_tape_ok_def, dependentFrameTheory.df_prepare_def,
  dependentFrameTheory.df_pending_def, dependentFrameTheory.df_emit_def, dependentFrameTheory.df_run_def,
  calculusFramesTheory.rc_pack_term_def, calculusFramesTheory.rc_pack_type_def,
  calculusWireTheory.rc_write_facts_def, requestGrowthWireTheory.rg_write_row_def,
  requestGrowthWireTheory.rg_write_rows_def, requestGrowthWireTheory.rg_context_packet_def,
  requestGrowthWireTheory.rg_packet_def, dependentFrameWordsTheory.df_frame_def,
  dependentFrameWordsTheory.df_parse_frame_def, dependentFrameWordsTheory.df_parse_capture_def,
  dependentFrameWordsTheory.df_parse_reopen_def, dependentFrameWordsTheory.df_parse_grow_def,
  dependentFrameWordsTheory.df_wire_with_def, dependentFlightWordsTheory.df_flight_with_def,
  dependentFrameServiceTheory.df_serve_def
];

(* A script's suspended PC is the length of the code preceding its residual
   suffix. Expressing subtraction with its natural bound gives the translator
   a total equation even before using the machine's suffix invariant. *)
val guarded_sub = prove (“!m n:num. m - n = if n <= m then m - n else 0”,
  rpt gen_tac >> rw[] >> decide_tac);

val _ = map translate [
  conversionSourceTheory.cs_at_def, conversionSourceTheory.cs_condition_def,
  conversionScriptMachineTheory.csw_step_total, conversionSourceCodeTheory.csc_step_def,
  conversionScriptMachineTheory.csw_ok_def, conversionScriptMachineTheory.csw_drop_def,
  conversionScriptMachineTheory.csw_drive_def,
  conversionScriptRowsTheory.csw_block_def, conversionScriptRowsTheory.csw_get_block_def,
  conversionScriptRowsTheory.csw_batch_def, conversionScriptRowsTheory.csw_get_batch_def,
  conversionScriptRowsTheory.csw_phase_def, conversionScriptRowsTheory.csw_phase_num_def,
  conversionScriptRowsTheory.csw_put_row_def, conversionScriptRowsTheory.csw_get_row_def,
  conversionScriptRowsTheory.csw_get_list_def,
  dependentFrameWordsTheory.df_capture_packet_def, dependentFrameWordsTheory.df_reopen_packet_def,
  dependentFrameWordsTheory.df_grow_packet_def,
  SIMP_RULE (srw_ss()) [dependentFrameWordsTheory.df_reopen_packet_def]
    dependentFlightWordsTheory.df_issue_packet_def,
  SIMP_RULE (srw_ss()) [dependentFrameWordsTheory.df_grow_packet_def]
    dependentFlightWordsTheory.df_issue_growth_packet_def,
  SIMP_RULE (srw_ss()) [dependentFrameWordsTheory.df_reopen_packet_def]
    dependentFlightWordsTheory.df_return_packet_def,
  conversionScriptFrameTheory.csw_parse_growth_def, conversionScriptFrameTheory.csw_decode_op_def,
  conversionScriptFrameTheory.csw_valid_action_def, conversionScriptFrameTheory.csw_fields_def,
  conversionScriptFrameTheory.csw_valid_frame_def, conversionScriptFrameTheory.csw_read_def,
  conversionScriptFrameTheory.csw_capture_route_def, conversionScriptFrameTheory.csw_typed_route_def,
  conversionScriptFrameTheory.csw_route_def, conversionScriptFrameTheory.csw_classify_def,
  conversionScriptFrameTheory.csw_act_def,
  conversionScriptPacketTheory.csw_put_event_def, conversionScriptPacketTheory.csw_get_event_def,
  conversionScriptPacketTheory.csw_checkpoint_def, conversionScriptPacketTheory.csw_get_checkpoint_def,
  conversionScriptPacketTheory.csw_parse_def, conversionScriptPacketTheory.csw_outcome_def,
  conversionScriptPacketTheory.csw_reply_def,
  conversionScriptWireTheory.csw_row_ok_def,
  PURE_REWRITE_RULE [pred_fun] conversionScriptWireTheory.csw_code_ok_def,
  conversionScriptWireTheory.csw_path_ok_def, conversionScriptWireTheory.csw_state_ok_def,
  conversionScriptWireTheory.csw_admit_def,
  ONCE_REWRITE_RULE [guarded_sub] conversionScriptWireTheory.csw_run_def,
  conversionScriptWireTheory.csw_wire_def
];

(* A stream can inspect earlier field values and the actual returning
   request. Only its selected, current proof obligations are evaluated. *)
val _ = map translate [
  replyProtocolTheory.rp_peek_def, replyProtocolTheory.rp_field_facts_def,
  replyProtocolTheory.rp_step_def, replyProtocolTheory.rp_walk_def,
  replyProtocolCutTheory.rp_checks_def, replyProtocolCutTheory.rp_check_code_def,
  replyProtocolCutTheory.rp_view_def,
  replyProtocolWordsTheory.rp_rows_def, replyProtocolWordsTheory.rp_assemble_def,
  replyProtocolWordsTheory.rp_decode_def, replyProtocolWordsTheory.rp_flat_def,
  replyProtocolWordsTheory.rp_read_rows_def, replyProtocolWordsTheory.rp_encode_def,
  replyProtocolWordsTheory.rp_parse_def, replyProtocolServiceTheory.rp_archive_def,
  replyProtocolServiceTheory.rp_address_def,
  (PURE_REWRITE_RULE [GSYM listTheory.REV_REVERSE_LEM] replyProtocolServiceTheory.rp_present_def),
  replyProtocolServiceTheory.rp_from_receipt_def, replyProtocolServiceTheory.rp_resume_def,
  replyProtocolServiceTheory.rp_wire_def
];

(* Coordinate readouts map a frozen old reply into the present chart. The
   inverse computation runs before re-entering the original return path. *)
val _ = map translate [
  dependentCoordinateProgramTheory.dcp_focus_def,
  dependentCoordinateProgramTheory.dcp_eval_def,
  REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] dependentCoordinateFiberTheory.dc_chart_ok_def,
  dependentCoordinateFiberTheory.dc_read_def,
  dependentCoordinateFiberTheory.dc_candidates_def,
  listTheory.EXISTS_DEF, dependentCoordinateFiberTheory.dc_splits_def,
  REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] dependentCoordinateFiberTheory.dc_discriminators_def,
  dependentCoordinateAuthorityTheory.dc_nat_word_def,
  dependentCoordinateAuthorityTheory.dc_image_key_def,
  dependentCoordinateAuthorityTheory.dc_observation_facts_def,
  dependentCoordinateTheory.dc_context_def,
  dependentCoordinateTheory.dc_ambiguous_def,
  dependentCoordinateTheory.dc_answer_def,
  dependentCoordinateTheory.dc_serve_def,
  residentChartTermWordsTheory.dc_step_def,
  residentChartTermWordsTheory.dc_unpack_def,
  residentChartTermWordsTheory.dc_parse_term_def,
  residentChartWordsTheory.dc_read_channel_def,
  residentChartWordsTheory.dc_read_chart_def,
  residentChartCallWordsTheory.dc_read_call_def,
  residentChartWireTheory.dc_read_issued_def,
  residentChartWireTheory.dc_read_image_def,
  residentChartWireTheory.dc_wire_with_def,
  residentChartServiceTheory.dc_wire_def
];

(* A read-only observation of an issued frame classifies every reply that
   matches its authenticated measurements under the current fact cut. *)
val _ = map translate [
  dependentCoordinateReadoutTheory.dck_scan_def,
  dependentCoordinateReadoutTheory.dck_classify_def,
  dependentCoordinateReadoutTheory.dck_signature_def,
  dependentCoordinateReadoutTheory.dck_respond_def,
  dependentCoordinateReadoutTheory.dck_gate_def,
  dependentCoordinateReadoutTheory.dck_read_def,
  coordinateReadoutWordsTheory.dck_option_words_def,
  coordinateReadoutWordsTheory.dck_result_words_def,
  coordinateReadoutServiceTheory.dck_call_def,
  coordinateReadoutServiceTheory.dck_wire_def
];

(* Move each consumed field using the authored resident program at this pair
   of actual receipt environments. Reconstruct and check the target protocol. *)
val _ = map translate [
  fieldRegraftWalkTheory.frw_address_def, fieldRegraftWalkTheory.frw_head_def,
  fieldRegraftWalkTheory.frw_one_def, fieldRegraftWalkTheory.frw_prefix_def,
  fieldRegraftWalkTheory.frw_walk_def,
  fieldRegraftFlightTheory.frg_unpack_def, fieldRegraftFlightTheory.frg_flight_def,
  fieldRegraftArchiveTheory.frg_issued_def, fieldRegraftArchiveTheory.frg_read_archive_def,
  fieldRegraftWordsTheory.frg_read_blocks_def, fieldRegraftWordsTheory.frg_parse_def,
  fieldRegraftWordsTheory.frg_wire_with_def,
  fieldRegraftServiceTheory.frg_path_def, fieldRegraftServiceTheory.frg_debt_def,
  fieldRegraftServiceTheory.frg_success_def, fieldRegraftServiceTheory.frg_target_def,
  fieldRegraftServiceTheory.frg_serve_def, fieldRegraftServiceTheory.frg_wire_def
];

(* Portable certificates of observations over completions and donated facts. *)
val _ = translate_no_ind gcdTheory.GCD_EFFICIENTLY;
Theorem affine_gcd_induction[local]:
  gcd_ind
Proof
  rw[fetch "-" "gcd_ind_def"] >> qid_spec_tac `v2` >> completeInduct_on `v1` >>
  rpt strip_tac >> qpat_x_assum `!x y. _ ==> P x y` irule >>
  rpt strip_tac >> gvs[] >> first_x_assum irule >> simp[]
QED
val _ = update_precondition affine_gcd_induction;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  residentCalculusTheory.rc_sem_type_def,
  replyProtocolObservationTheory.rpo_address_def,replyProtocolObservationTheory.rpo_event_def,
  replyProtocolObservationTheory.rpo_describe_def,replyProtocolObservationTheory.rpo_at_def,
  holeDonationTheory.hd_residue_def,holeDonationTheory.hd_outstanding_def,holeDonationTheory.hd_probe_def,
  holeProtocolTheory.hp_env_def,holeProtocolTheory.hp_term_def,holeProtocolTheory.hp_type_def,
  holeProtocolTheory.hp_ground_def,holeProtocolTheory.hp_fact_def,holeProtocolTheory.hp_field_def,
  holeProtocolTheory.hp_addr_def,holeProtocolTheory.hp_expose_def,holeProtocolTheory.hp_run_def,
  holeProtocolTheory.hp_build_def,holeProtocolTheory.hp_compile_def,holeProtocolTheory.hp_pack_def,
  rich_listTheory.REPLICATE, listTheory.FIND_thm, holeFutureCertificateTheory.hfc_locals_def,holeFutureCertificateTheory.hfc_enter_def,
  holeFutureCertificateTheory.hfc_view_def,
  holeFutureUniformTheory.hfu_number_def, holeFutureUniformTheory.hfu_learn_def,
  holeFutureUniformTheory.hfu_same_def, holeFutureUniformTheory.hfu_guard_def,
  holeAffineGuardRowsTheory.hag_gap_def, holeAffineGuardRowsTheory.hag_modulus_def,
  holeAffineGuardRowsTheory.hag_reject_def,
  holeAffineGuardTheory.hag_coeff_def, holeAffineGuardTheory.hag_rows_def,
  holeAffineGuardTheory.hag_impossible_def,
  holeFutureUniformTheory.hfu_pin_var_def, holeFutureUniformTheory.hfu_specialize_def,
  holeFutureUniformTheory.hfu_false_def,
  holeFutureUniformTheory.hfu_terms_def, holeFutureUniformTheory.hfu_head_terms_def,
  holeFutureUniformTheory.hfu_components_def, holeFutureUniformTheory.hfu_val_def,
  holeFutureUniformTheory.hfu_addr_def, holeFutureUniformTheory.hfu_fact_def,
  holeFutureUniformTheory.hfu_descriptor_def, holeFutureUniformTheory.hfu_leaf_def,
  holeFutureUniformTheory.hfu_tree_def, holeFutureUniformTheory.hfu_check_def,
  holeFutureWordsTheory.hfw_address_def,holeFutureWordsTheory.hfw_event_def,
  holeFutureWordsTheory.hfw_facts_def,holeFutureWordsTheory.hfw_screen_def,
  holeFutureWordsTheory.hfw_descriptor_def,holeFutureWordsTheory.hfw_context_def,
  holeFutureWordsTheory.hfw_slots_def,holeFutureWordsTheory.hfw_decode_def,
  holeFutureWordsTheory.hfw_claim_def, holeFutureWordsTheory.hfw_neg_check_def,holeFutureWireTheory.hfw_serve_def,
  holeFutureWireTheory.hfw_wire_def];

(* Forecast a stored reply with its own flight, prefix and lexical telescope. *)
val _ = map translate [framedFutureTheory.ff_read_def,
  framedFutureTheory.ff_serve_def,framedFutureTheory.ff_wire_def];

val _ = next_ml_names := ["vat_wire"];
val wire_cert = translate vatWireTheory.vat_wire_def;
(* Keep the machine's total calling convention observable here. A translation
   that acquires a side condition no longer implements this protocol. *)
val _ = if null (hyp wire_cert) andalso
           aconv (concl wire_cert) “(LIST_TYPE NUM --> LIST_TYPE NUM) vat_wire vat_wire_v”
        then () else raise Fail "vat_wire translation acquired a precondition";
Theorem worker_certificate = wire_cert

val kernel_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val kernel_ast = ml_progLib.get_prog kernel_state;
Definition kernel_ast_def:
  kernel_ast = ^kernel_ast
End

Theorem kernel_declarations =
  ml_progLib.get_Decls_thm kernel_state |> PURE_REWRITE_RULE [GSYM kernel_ast_def]

val worker_env = List.nth (snd (strip_comb (concl kernel_declarations)), 3);
Theorem worker_lookup =
  ml_progLib.nsLookup_conv “nsLookup ^worker_env.v (Short «vat_wire»)”

Theorem kernel_input_roundtrip =
  Q.INST [`ds` |-> `kernel_ast`] exportEncodingTheory.serialize_kernel_roundtrip
