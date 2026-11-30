(*
  The living display's program: the translated declarations of lturn, then
  the journaling shim, then the host loop (vatHost).  Every vat of the
  interface runs this one program; its role comes from the first message it
  consumes.

    living_prog = living_decs ++ shim_decs ++ host_decs ...

  By the host construction its interaction tree is the journaling vat whose
  resident is lturn (living_prog_host_tree), so vatNode's crash refinement,
  vatCluster's refinement and the cut theorems of deep/screenshot apply to it.
*)
Theory livingProg
Ancestors
  living livingTrans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "livingTrans";

Definition living_decs_def:
  living_decs = ^(vatHostLib.current_prog ())
End

Definition living_prog_def:
  living_prog = host_prog living_decs «lturn_str» «linit_st» «lboot_str»
End

val hosted = vatHostLib.host_prog_thms
  { tn = “«lturn_str»”, inn = “«linit_st»”, bn = “«lboot_str»”,
    turn_cert = lturn_str_cert, init_cert = linit_st_cert,
    boot_cert = lboot_str_cert, prog_def = SOME living_decs_def };

Theorem living_prog_host_tree =
  REWRITE_RULE [GSYM living_prog_def] (#host_tree hosted)

Theorem living_prog_vat_tree =
  REWRITE_RULE [GSYM living_prog_def] (#vat_tree hosted)

Theorem living_prog_mrun =
  REWRITE_RULE [GSYM living_prog_def] (#mrun hosted)
