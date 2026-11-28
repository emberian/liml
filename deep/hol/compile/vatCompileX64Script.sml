(*
  vat_prog compiled for x64 by evaluating the compiler in the logic.
  The build also writes the assembly file vat.x64.S from the theorem's bytes.
*)
Theory vatCompileX64
Ancestors
  vatProg x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem vat_x64_compiled =
  eval_cake_compile_x64 "vat_x64_" vat_prog_def "vat.x64.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   discharged for any x64 machine configuration. *)
Theorem vat_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config x64_backend_config vat_prog =
    SOME (vat_x64_code, vat_x64_data, vat_x64_info) ∧
  backend_config_ok x64_config x64_backend_config ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config x64_backend_config mc
Proof
  strip_tac >>
  simp[vat_x64_compiled, x64_backend_config_ok, x64_machine_config_ok, x64_init_ok]
QED
