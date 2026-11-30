(*
  The keeperU vat: its translated declarations, then the journaling shim, then
  the host loop (vatHost).  This is the program compiled in the logic
  (../upgradec) and run.
*)
Theory keeperUProg
Ancestors
  keeperUTrans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "keeperUTrans";

Definition keeperU_decs_def:
  keeperU_decs = ^(vatHostLib.current_prog ())
End

Definition keeperU_prog_def:
  keeperU_prog = host_prog keeperU_decs «keeperu_str» «keeperu_init» «keeperu_boot»
End

val thms = vatHostLib.host_prog_thms
  { tn = “«keeperu_str»”, inn = “«keeperu_init»”, bn = “«keeperu_boot»”,
    turn_cert = keeperu_str_cert, init_cert = keeperu_init_cert,
    boot_cert = keeperu_boot_cert, prog_def = SOME keeperU_decs_def };

Theorem keeperU_prog_host_tree =
  REWRITE_RULE [GSYM keeperU_prog_def] (#host_tree thms)

Theorem keeperU_prog_vat_tree =
  REWRITE_RULE [GSYM keeperU_prog_def] (#vat_tree thms)

Theorem keeperU_prog_mrun =
  REWRITE_RULE [GSYM keeperU_prog_def] (#mrun thms)
