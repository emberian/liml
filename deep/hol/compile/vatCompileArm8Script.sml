(*
  vat_prog compiled for arm8 by evaluating the compiler in the logic.
  The build also writes the assembly file vat.arm8.S from the theorem's bytes.
*)
Theory vatCompileArm8
Ancestors
  vatProg arm8_configProof backendProof
Libs
  preamble eval_cake_compile_arm8Lib

Theorem vat_arm8_compiled_thm =
  eval_cake_compile_arm8 "vat_arm8_" vat_prog_def "vat.arm8.S";

val _ = print ("\nRESULT: " ^ thm_to_string vat_arm8_compiled_thm ^ "\n");

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   discharged for any arm8 machine configuration.  The backend configuration is
   the default one with the register-allocation oracle the build computed. *)
Theorem vat_arm8_loadable:
  is_arm8_machine_config mc ⇒
  compile arm8_config (set_oracle arm8_backend_config vat_arm8_oracle) vat_prog =
    SOME (vat_arm8_code, vat_arm8_data, vat_arm8_info) ∧
  backend_config_ok arm8_config (set_oracle arm8_backend_config vat_arm8_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok arm8_config (set_oracle arm8_backend_config vat_arm8_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 vat_arm8_compiled_thm]
  >- (assume_tac arm8_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[arm8_machine_config_ok]
  >- (drule arm8_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
