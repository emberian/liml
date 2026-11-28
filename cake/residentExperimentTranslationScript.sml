Theory residentExperimentTranslation
Ancestors vatTranslation residentExperimentWire residentExperimentWords residentExperiment
          replyAdaptive replyProtocolService framedFutureObservation ml_translator list
Libs preamble ml_translatorLib

val _ = translation_extends "vatTranslation";
val _ = use_full_type_names := false;
val observer_certificates = map translate [
  (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] rpa_admits_def),
  rpa_next_def, reo_regs_def, reo_slot_def, reo_guard_def, reo_act_def,
  reo_choose_def, reo_refused_def, reo_run_def,
  rew_code_def, rew_read_def, rew_bank_def, rew_save_def, rew_restore_def,
  rp_packet_def, ff_head_def, ff_observe_def, rew_view_def, rew_show_def,
  rew_output_def, rew_run_def, rew_serve_def, rew_wire_def
];
val wire_cert = List.last observer_certificates;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert) “(LIST_TYPE NUM --> LIST_TYPE NUM) rew_wire rew_wire_v”
  then () else raise Fail "observer entry point acquired a precondition";

Theorem translated_rew_wire:
  AppReturns (LIST_TYPE NUM input) rew_wire_v (LIST_TYPE NUM (rew_wire input))
Proof simp[BETA_RULE (REWRITE_RULE [Arrow_def] (List.last observer_certificates))]
QED

val observer_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val observer_program = ml_progLib.get_prog observer_state;
Definition rew_ast_def:
  rew_ast = ^observer_program
End
Theorem observer_declarations =
  ml_progLib.get_Decls_thm observer_state |> PURE_REWRITE_RULE [GSYM rew_ast_def]
