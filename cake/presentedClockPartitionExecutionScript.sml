Theory presentedClockPartitionExecution
Ancestors
  presentedClockPartitionTranslation presentedClockPartitionWire presentedClockPartitionWords
  interactionResidentParts ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "presentedClockPartitionTranslation";
val _ = use_full_type_names := false;
val _ = translate pcp_get_def;
val _ = next_ml_names := ["pcp_wire"];
val wire_cert = translate pcp_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
   “(LIST_TYPE NUM --> LIST_TYPE NUM) pcp_wire pcp_wire_v”
  then () else raise Fail "clock partition word checker acquired a calling precondition";

Theorem pcp_wire_returns:
  AppReturns (LIST_TYPE NUM input) pcp_wire_v (LIST_TYPE NUM (pcp_wire input))
Proof simp[BETA_RULE (REWRITE_RULE [Arrow_def] wire_cert)]
QED

Triviality pcp_returns_overlap:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Triviality pcp_words_unique:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

val input_rep = MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)
  |> REWRITE_RULE [IsTypeRep_def];

Theorem pcp_wire_execution:
  AppReturns (LIST_TYPE NUM input) pcp_wire_v (LIST_TYPE NUM out) <=> pcp_wire input = out
Proof
  reverse eq_tac >- (strip_tac >> gvs[pcp_wire_returns]) >> strip_tac >>
  `?u. LIST_TYPE NUM out u /\ LIST_TYPE NUM (pcp_wire input) u`
    by metis_tac[pcp_returns_overlap,pcp_wire_returns,input_rep] >>
  metis_tac[pcp_words_unique]
QED

Theorem pcp_wire_verified_partition =
  Q.INST [`out` |-> `[1]`] pcp_wire_execution
  |> REWRITE_RULE [pcp_wire_accept,pcp_words_exact]

Theorem pcp_native_packet_accept:
  AppReturns (LIST_TYPE NUM (pcp_packet n tables pairs reps rows)) pcp_wire_v
    (LIST_TYPE NUM [1]) <=> pcp_words_check n tables pairs reps rows
Proof
  Cases_on `pcp_words_check n tables pairs reps rows` >> simp[pcp_wire_execution,pcp_wire_packet]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition pcp_ast_def:
  pcp_ast = ^(ml_progLib.get_prog program_state)
End
Theorem pcp_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM pcp_ast_def]
Theorem pcp_parser_roundtrip = Q.INST [`ds` |-> `pcp_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl pcp_declarations)), 3);
Theorem pcp_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «pcp_wire»)”
