(*
  board_prog compiled for x64 by evaluating the compiler in the logic.
  The build also writes the assembly file board.x64.S from the theorem's bytes.
*)
Theory boardCompileX64
Ancestors
  boardProg x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem board_x64_compiled_thm =
  eval_cake_compile_x64 "board_x64_" board_prog_def "board.x64.S";

val _ = print ("\nRESULT: " ^ thm_to_string board_x64_compiled_thm ^ "\n");

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   discharged for any x64 machine configuration.  The backend configuration is
   the default one with the register-allocation oracle the build computed. *)
Theorem board_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config (set_oracle x64_backend_config board_x64_oracle) board_prog =
    SOME (board_x64_code, board_x64_data, board_x64_info) ∧
  backend_config_ok x64_config (set_oracle x64_backend_config board_x64_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config (set_oracle x64_backend_config board_x64_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 board_x64_compiled_thm]
  >- (assume_tac x64_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[x64_machine_config_ok]
  >- (drule x64_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
