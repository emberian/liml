(*
  The counter1 vat: its translated declarations, then the journaling shim, then
  the host loop (vatHost).  This is the program compiled in the logic
  (../upgradec) and run.
*)
Theory counter1Prog
Ancestors
  counter1Trans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "counter1Trans";

Definition counter1_decs_def:
  counter1_decs = ^(vatHostLib.current_prog ())
End

Definition counter1_prog_def:
  counter1_prog = host_prog counter1_decs «counter1_str» «counter1_init» «counter1_boot»
End

val thms = vatHostLib.host_prog_thms
  { tn = “«counter1_str»”, inn = “«counter1_init»”, bn = “«counter1_boot»”,
    turn_cert = counter1_str_cert, init_cert = counter1_init_cert,
    boot_cert = counter1_boot_cert, prog_def = SOME counter1_decs_def };

Theorem counter1_prog_host_tree =
  REWRITE_RULE [GSYM counter1_prog_def] (#host_tree thms)

Theorem counter1_prog_vat_tree =
  REWRITE_RULE [GSYM counter1_prog_def] (#vat_tree thms)

Theorem counter1_prog_mrun =
  REWRITE_RULE [GSYM counter1_prog_def] (#mrun thms)
