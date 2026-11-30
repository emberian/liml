(*
  The counterU vat: its translated declarations, then the journaling shim, then
  the host loop (vatHost).  This is the program compiled in the logic
  (../upgradec) and run.
*)
Theory counterUProg
Ancestors
  counterUTrans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "counterUTrans";

Definition counterU_decs_def:
  counterU_decs = ^(vatHostLib.current_prog ())
End

Definition counterU_prog_def:
  counterU_prog = host_prog counterU_decs «counteru_str» «counteru_init» «counteru_boot»
End

val thms = vatHostLib.host_prog_thms
  { tn = “«counteru_str»”, inn = “«counteru_init»”, bn = “«counteru_boot»”,
    turn_cert = counteru_str_cert, init_cert = counteru_init_cert,
    boot_cert = counteru_boot_cert, prog_def = SOME counterU_decs_def };

Theorem counterU_prog_host_tree =
  REWRITE_RULE [GSYM counterU_prog_def] (#host_tree thms)

Theorem counterU_prog_vat_tree =
  REWRITE_RULE [GSYM counterU_prog_def] (#vat_tree thms)

Theorem counterU_prog_mrun =
  REWRITE_RULE [GSYM counterU_prog_def] (#mrun thms)
