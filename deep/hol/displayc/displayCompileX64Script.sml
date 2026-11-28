(*
  display_prog compiled for x64 by evaluating the compiler in the logic.
  The build also writes the assembly file display.x64.S from the theorem's
  bytes; that file is what deep/display links.
*)
Theory displayCompileX64
Ancestors
  displayProg x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem display_x64_compiled_thm =
  eval_cake_compile_x64 "display_x64_" display_prog_def "display.x64.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   for any x64 machine configuration. *)
Theorem display_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config (set_oracle x64_backend_config display_x64_oracle) display_prog =
    SOME (display_x64_code, display_x64_data, display_x64_info) ∧
  backend_config_ok x64_config (set_oracle x64_backend_config display_x64_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config (set_oracle x64_backend_config display_x64_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 display_x64_compiled_thm]
  >- (assume_tac x64_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[x64_machine_config_ok]
  >- (drule x64_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
