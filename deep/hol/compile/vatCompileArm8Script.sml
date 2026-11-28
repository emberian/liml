(*
  vat_prog compiled for arm8 by evaluating the compiler in the logic.
  The build also writes the assembly file vat.arm8.S from the theorem's bytes.
*)
Theory vatCompileArm8
Ancestors
  vatProg arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem vat_arm8_compiled =
  eval_cake_compile_arm8 "vat_arm8_" vat_prog_def "vat.arm8.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   discharged for any arm8 machine configuration. *)
Theorem vat_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config arm8_backend_config vat_prog =
    SOME (vat_arm8_code, vat_arm8_data, vat_arm8_info) ∧
  backend_config_ok arm8_config arm8_backend_config ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config arm8_backend_config mc
Proof
  strip_tac >>
  simp[vat_arm8_compiled, arm8_backend_config_ok, arm8_machine_config_ok, arm8_init_ok]
QED
