(*
  keeperU_prog compiled for x64 by evaluating the compiler in the logic.  The
  build writes keeperU.x64.S from the theorem's bytes; deep/upgrade links it.
*)
Theory keeperUCompileX64
Ancestors
  keeperUProg x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem keeperU_x64_compiled_thm =
  eval_cake_compile_x64 "keeperU_x64_" keeperU_prog_def "keeperU.x64.S";

Theorem keeperU_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config (set_oracle x64_backend_config keeperU_x64_oracle) keeperU_prog =
    SOME (keeperU_x64_code, keeperU_x64_data, keeperU_x64_info) ∧
  backend_config_ok x64_config (set_oracle x64_backend_config keeperU_x64_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config (set_oracle x64_backend_config keeperU_x64_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 keeperU_x64_compiled_thm]
  >- (assume_tac x64_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[x64_machine_config_ok]
  >- (drule x64_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
