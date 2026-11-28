(*
  Compile the shipped worker for ARMv8 by evaluating the CakeML compiler
  inside the logic. The assembly written here is the file that is linked.
*)
Theory liveStateArm8Compile
Ancestors
  liveStateProg
Libs
  preamble eval_cake_compile_arm8Lib

Theorem liveState_arm8_compiled =
  eval_cake_compile_arm8 "arm8_" liveState_prog_def "liveState-arm8.S";
