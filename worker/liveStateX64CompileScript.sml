(*
  Compile the shipped worker for x64 by evaluating the CakeML compiler
  inside the logic. The assembly written here is the file that is linked.
*)
Theory liveStateX64Compile
Ancestors
  liveStateProg
Libs
  preamble eval_cake_compile_x64Lib

Theorem liveState_x64_compiled =
  eval_cake_compile_x64 "x64_" liveState_prog_def "liveState-x64.S";
