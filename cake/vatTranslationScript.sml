Theory vatTranslation
Ancestors
  liveVat vatTurns vatProgram residentExpr residentExecution vatWire std_prelude exportEncoding
Libs
  preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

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
  vatWireTheory.do_eval_expr_def
];

val _ = next_ml_names := ["vat_wire"];
val wire_cert = translate vatWireTheory.vat_wire_def;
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
