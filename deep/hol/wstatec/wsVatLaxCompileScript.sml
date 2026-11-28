(*
  The accept-everything twin compiled for both targets. Test-only: it is
  what tests/always_accept.py runs beside the worker.
*)
Theory wsVatLaxCompile
Ancestors
  wsVat
Libs
  preamble eval_cake_compile_x64Lib eval_cake_compile_arm8Lib

Theorem ws_lax_vat_x64_compiled_thm =
  eval_cake_compile_x64 "ws_lax_vat_x64_" ws_lax_vat_prog_def "wsvatLax.x64.S";

Theorem ws_lax_vat_arm8_compiled_thm =
  eval_cake_compile_arm8 "ws_lax_vat_arm8_" ws_lax_vat_prog_def "wsvatLax.arm8.S";
