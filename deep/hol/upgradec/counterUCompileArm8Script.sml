(*
  counterU_prog compiled for arm8 by evaluating the compiler in the logic.  The
  build writes counterU.arm8.S from the theorem's bytes; deep/upgrade links it.
*)
Theory counterUCompileArm8
Ancestors
  counterUProg arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem counterU_arm8_compiled_thm =
  eval_cake_compile_arm8 "counterU_arm8_" counterU_prog_def "counterU.arm8.S";

Theorem counterU_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config (set_oracle arm8_backend_config counterU_arm8_oracle) counterU_prog =
    SOME (counterU_arm8_code, counterU_arm8_data, counterU_arm8_info) ∧
  backend_config_ok arm8_config (set_oracle arm8_backend_config counterU_arm8_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config (set_oracle arm8_backend_config counterU_arm8_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 counterU_arm8_compiled_thm]
  >- (assume_tac arm8_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[arm8_machine_config_ok]
  >- (drule arm8_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
