(*
  ws_vat_prog compiled for x64 by evaluating the compiler in the logic.
  The build also writes the assembly file wsvat.x64.S from the theorem's
  bytes; that file is what is linked and run.
*)
Theory wsVatCompileX64
Ancestors
  wsVat x64_configProof backendProof
Libs
  preamble eval_cake_compile_x64Lib

Theorem ws_vat_x64_compiled_thm =
  eval_cake_compile_x64 "ws_vat_x64_" ws_vat_prog_def "wsvat.x64.S";

(* Every hypothesis of resumeReplayTheory.loaded_def except `installed`,
   for any x64 machine configuration. *)
Theorem ws_vat_x64_loadable:
  is_x64_machine_config mc ⇒
  compile x64_config (set_oracle x64_backend_config ws_vat_x64_oracle) ws_vat_prog =
    SOME (ws_vat_x64_code, ws_vat_x64_data, ws_vat_x64_info) ∧
  backend_config_ok x64_config (set_oracle x64_backend_config ws_vat_x64_oracle) ∧
  lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok x64_config (set_oracle x64_backend_config ws_vat_x64_oracle) mc
Proof
  strip_tac >> rpt conj_tac
  >- simp[cj 1 ws_vat_x64_compiled_thm]
  >- (assume_tac x64_backend_config_ok >>
      gvs[backend_config_ok_def, backendTheory.set_oracle_def])
  >- simp[x64_machine_config_ok]
  >- (drule x64_init_ok >>
      gvs[mc_init_ok_def, backendTheory.set_oracle_def])
QED
