(*
  Compile the test-only accept-everything twin for both targets.
*)
Theory liveStateLaxCompile
Ancestors
  liveStateLaxProg
Libs
  preamble eval_cake_compile_x64Lib eval_cake_compile_arm8Lib

Theorem liveStateLax_x64_compiled =
  eval_cake_compile_x64 "lax_x64_" liveStateLax_prog_def "liveStateLax-x64.S";

Theorem liveStateLax_arm8_compiled =
  eval_cake_compile_arm8 "lax_arm8_" liveStateLax_prog_def "liveStateLax-arm8.S";
