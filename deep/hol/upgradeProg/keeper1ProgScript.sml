(*
  The keeper1 vat: its translated declarations, then the journaling shim, then
  the host loop (vatHost).  This is the program compiled in the logic
  (../upgradec) and run.
*)
Theory keeper1Prog
Ancestors
  keeper1Trans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "keeper1Trans";

Definition keeper1_decs_def:
  keeper1_decs = ^(vatHostLib.current_prog ())
End

Definition keeper1_prog_def:
  keeper1_prog = host_prog keeper1_decs «keeper1_str» «keeper1_init» «keeper1_boot»
End

val thms = vatHostLib.host_prog_thms
  { tn = “«keeper1_str»”, inn = “«keeper1_init»”, bn = “«keeper1_boot»”,
    turn_cert = keeper1_str_cert, init_cert = keeper1_init_cert,
    boot_cert = keeper1_boot_cert, prog_def = SOME keeper1_decs_def };

Theorem keeper1_prog_host_tree =
  REWRITE_RULE [GSYM keeper1_prog_def] (#host_tree thms)

Theorem keeper1_prog_vat_tree =
  REWRITE_RULE [GSYM keeper1_prog_def] (#vat_tree thms)

Theorem keeper1_prog_mrun =
  REWRITE_RULE [GSYM keeper1_prog_def] (#mrun thms)
