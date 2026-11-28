Theory chartSafetyTranslation
Ancestors chartSafetyCoreTranslation chartSafetyGame chartSafetyCertificate chartSafetyRegion chartSafetySynthesis chartSafetyWire chartSafetyFrames
          exportEncoding ml_translator list option alist chartSafetyArena
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyCoreTranslation";
val _ = use_full_type_names := false;

(* Chart width is positive even for an empty arena. Totalize the arithmetic
   helper so the generated closure can be called on every word-list packet. *)
Definition csw_owner_def:
  csw_owner (w:num) (v:num) = if w = 0 then 0 else v DIV w
End
Triviality csw_chart_owner:
  v DIV cg_width states = csw_owner (cg_width states) v
Proof simp[csw_owner_def,cg_width_def]
QED
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  csw_owner_def, optionTheory.OPTION_BIND_def, REWRITE_RULE [csw_chart_owner] cg_stable_def, cg_available_def, cg_reduce_at_def, cg_reduce_def,
  cg_root_def, cg_lift_def, cg_choose_in_def, cg_assign_def,
  cgk_pairs_def, cgk_solve_def, GSYM cgk_solve_exact, cg_check_def, alistTheory.ALOOKUP_def, optionTheory.IS_NONE_DEF,
  cgc_before_def, cgc_trial_def, cgc_partition_def, cgc_refutes_def, cgc_region_def,
  cgc_move_def, cgc_link_def, cgc_verify_def, csw_action_def, csw_node_def, csw_edge_def,
  csw_solve_def, csw_check_def, csw_local_def
];
val _ = next_ml_names := ["csw_wire"];
val wire_cert = translate csw_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
             “(LIST_TYPE NUM --> LIST_TYPE NUM) csw_wire csw_wire_v” then ()
        else raise Fail "chart safety word closure acquired a precondition";

Theorem csw_wire_returns:
  AppReturns (LIST_TYPE NUM input) csw_wire_v (LIST_TYPE NUM (csw_wire input))
Proof simp[BETA_RULE (REWRITE_RULE [Arrow_def] wire_cert)]
QED
Theorem csw_solver_returns:
  AppReturns (LIST_TYPE NUM (csw_packet states charts)) csw_wire_v
    (LIST_TYPE NUM (case cg_solution (MAP csw_node states) (MAP (MAP csw_edge) charts) of
      NONE => [] | SOME cert => 1n::csw_put_cert cert))
Proof
  mp_tac (Q.INST [`input` |-> `csw_packet states charts`] csw_wire_returns) >> simp[csw_solve_exact]
QED
Theorem csw_certificate_returns:
  AppReturns (LIST_TYPE NUM (csw_check_packet states charts (win,policy,ranks))) csw_wire_v
    (LIST_TYPE NUM [if cg_check (MAP csw_node states) (MAP (MAP csw_edge) charts) win policy ranks then 1n else 0])
Proof
  mp_tac (Q.INST [`input` |-> `csw_check_packet states charts (win,policy,ranks)`] csw_wire_returns) >> simp[csw_check_exact]
QED

Theorem csw_local_certificate_returns:
  AppReturns (LIST_TYPE NUM (csw_local_packet states charts (win,policy,ranks))) csw_wire_v
    (LIST_TYPE NUM [if cgc_verify (MAP csw_node states) (MAP (MAP csw_edge) charts) win policy ranks then 1n else 0])
Proof
  mp_tac (Q.INST [`input` |-> `csw_local_packet states charts (win,policy,ranks)`] csw_wire_returns) >> simp[csw_local_exact]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition csw_ast_def:
  csw_ast = ^(ml_progLib.get_prog program_state)
End
Theorem csw_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM csw_ast_def]
Theorem csw_parse_roundtrip = Q.INST [`ds` |-> `csw_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl csw_declarations)), 3);
Theorem csw_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «csw_wire»)”
