(*
  display_prog compiled for arm8 by evaluating the compiler in the logic.
  The build also writes the assembly file display.arm8.S from the theorem's
  bytes; that file is what deep/display links.
*)
Theory displayCompileArm8
Ancestors
  displayProg arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem display_arm8_compiled_thm =
  eval_cake_compile_arm8 "display_arm8_" display_prog_def "display.arm8.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   for any arm8 machine configuration. *)
Theorem display_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config (set_oracle arm8_backend_config display_arm8_oracle) display_prog =
    SOME (display_arm8_code, display_arm8_data, display_arm8_info) ∧
  backend_config_ok arm8_config (set_oracle arm8_backend_config display_arm8_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config (set_oracle arm8_backend_config display_arm8_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 display_arm8_compiled_thm]
  >- (assume_tac arm8_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[arm8_machine_config_ok]
  >- (drule arm8_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
