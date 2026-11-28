Theory generativeFrameTranslation
Ancestors generativeFrameWire generativeFrame interactionResidentParts interactionResidentWords
          requestTicketAction requestTransport transportHolonomy exportEncoding std_prelude ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  ml_translatorTheory.MEMBER_def, listTheory.LENGTH, listTheory.MAP,
  listTheory.APPEND, listTheory.FLAT, listTheory.EVERY_DEF,
  ird_word_def, iwr_word_def, ird_bit_def, iwr_bit_def,
  ird_pair_def, iwr_pair_def, ird_many_def, ird_list_def, iwr_list_def,
  odd_swaps_def, rq_bit_def, rq_port_def, rq_clock_code_def,
  rq_flip_ticket_def
];
Theorem gfw_flip_total:
  !t. rq_flip_ticket_side t
Proof
  rw[DB.fetch "-" "rq_flip_ticket_side_def"] >> `t MOD 2 < 2` by simp[] >> decide_tac
QED
val _ = update_precondition gfw_flip_total;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  rq_ticket_move_def, gf_at_def, gf_scope_def, gf_select_def,
  gf_compile_def, gf_answer_def, gf_paid_def, gf_stamp_def, gf_run_def,
  gfw_get_rows_def, gfw_put_rows_def, gfw_get_image_def, gfw_put_image_def,
  gfw_issue_def, gfw_deliver_def
];
val _ = next_ml_names := ["gfw_wire"];
val cert = translate gfw_wire_def;
val _ = if null (hyp cert) andalso aconv (concl cert)
            “(LIST_TYPE NUM --> LIST_TYPE NUM) gfw_wire gfw_wire_v” then ()
        else raise Fail "generative frame translator left a precondition";
Theorem gfw_returns:
  AppReturns (LIST_TYPE NUM input) gfw_wire_v (LIST_TYPE NUM (gfw_wire input))
Proof simp[BETA_RULE (REWRITE_RULE [Arrow_def] cert)]
QED
Theorem gfw_native_issue:
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows fs ++ gfw_put_image im))) gfw_wire_v
    (LIST_TYPE NUM (gfw_issue fs im))
Proof metis_tac[gfw_wire_issue,gfw_returns]
QED
Theorem gfw_native_return:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
  gf_run NONE fs env h path plan = [1] ==>
  AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows later ++
    gfw_wire (0::(gfw_put_rows fs ++ gfw_put_image (k,p,d,c,h,path,rows)))))) gfw_wire_v
    (LIST_TYPE NUM (gf_run (SOME a) later env h path plan))
Proof metis_tac[gfw_issue_resume,gfw_returns]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gfw_ast_def:
  gfw_ast = ^(ml_progLib.get_prog state)
End
Theorem gfw_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gfw_ast_def]
Theorem gfw_parse_roundtrip = Q.INST [`ds` |-> `gfw_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gfw_declarations)), 3);
Theorem gfw_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gfw_wire»)”
