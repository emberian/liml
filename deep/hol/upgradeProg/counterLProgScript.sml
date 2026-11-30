(*
  The counterL vat: its translated declarations, then the journaling shim, then
  the host loop (vatHost).  This is the program compiled in the logic
  (../upgradec) and run.
*)
Theory counterLProg
Ancestors
  counterLTrans counterUTrans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "counterLTrans";

Definition counterL_decs_def:
  counterL_decs = ^(vatHostLib.current_prog ())
End

Definition counterL_prog_def:
  counterL_prog = host_prog counterL_decs «counterl_str» «counteru_init» «counteru_boot»
End

val thms = vatHostLib.host_prog_thms
  { tn = “«counterl_str»”, inn = “«counteru_init»”, bn = “«counteru_boot»”,
    turn_cert = counterl_str_cert, init_cert = counterUTransTheory.counteru_init_cert,
    boot_cert = counterUTransTheory.counteru_boot_cert, prog_def = SOME counterL_decs_def };

Theorem counterL_prog_host_tree =
  REWRITE_RULE [GSYM counterL_prog_def] (#host_tree thms)

Theorem counterL_prog_vat_tree =
  REWRITE_RULE [GSYM counterL_prog_def] (#vat_tree thms)

Theorem counterL_prog_mrun =
  REWRITE_RULE [GSYM counterL_prog_def] (#mrun thms)
