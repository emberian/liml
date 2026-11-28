(*
  ws_vat_prog compiled for arm8 by evaluating the compiler in the logic.
  The build also writes the assembly file wsvat.arm8.S from the theorem's
  bytes; that file is what is linked and run.
*)
Theory wsVatCompileArm8
Ancestors
  wsVat arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem ws_vat_arm8_compiled_thm =
  eval_cake_compile_arm8 "ws_vat_arm8_" ws_vat_prog_def "wsvat.arm8.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   for any arm8 machine configuration. *)
Theorem ws_vat_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config (set_oracle arm8_backend_config ws_vat_arm8_oracle) ws_vat_prog =
    SOME (ws_vat_arm8_code, ws_vat_arm8_data, ws_vat_arm8_info) ∧
  backend_config_ok arm8_config (set_oracle arm8_backend_config ws_vat_arm8_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config (set_oracle arm8_backend_config ws_vat_arm8_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 ws_vat_arm8_compiled_thm]
  >- (assume_tac arm8_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[arm8_machine_config_ok]
  >- (drule arm8_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
