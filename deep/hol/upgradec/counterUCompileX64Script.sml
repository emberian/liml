(*
  counterU_prog compiled for x64 by evaluating the compiler in the logic.  The
  build writes counterU.x64.S from the theorem's bytes; deep/upgrade links it.
*)
Theory counterUCompileX64
Ancestors
  counterUProg x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem counterU_x64_compiled_thm =
  eval_cake_compile_x64 "counterU_x64_" counterU_prog_def "counterU.x64.S";

Theorem counterU_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config (set_oracle x64_backend_config counterU_x64_oracle) counterU_prog =
    SOME (counterU_x64_code, counterU_x64_data, counterU_x64_info) ∧
  backend_config_ok x64_config (set_oracle x64_backend_config counterU_x64_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config (set_oracle x64_backend_config counterU_x64_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 counterU_x64_compiled_thm]
  >- (assume_tac x64_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[x64_machine_config_ok]
  >- (drule x64_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
