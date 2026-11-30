(*
  counter1_prog compiled for arm8 by evaluating the compiler in the logic.  The
  build writes counter1.arm8.S from the theorem's bytes; deep/upgrade links it.
*)
Theory counter1CompileArm8
Ancestors
  counter1Prog arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem counter1_arm8_compiled_thm =
  eval_cake_compile_arm8 "counter1_arm8_" counter1_prog_def "counter1.arm8.S";

Theorem counter1_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config (set_oracle arm8_backend_config counter1_arm8_oracle) counter1_prog =
    SOME (counter1_arm8_code, counter1_arm8_data, counter1_arm8_info) ∧
  backend_config_ok arm8_config (set_oracle arm8_backend_config counter1_arm8_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config (set_oracle arm8_backend_config counter1_arm8_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 counter1_arm8_compiled_thm]
  >- (assume_tac arm8_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[arm8_machine_config_ok]
  >- (drule arm8_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
