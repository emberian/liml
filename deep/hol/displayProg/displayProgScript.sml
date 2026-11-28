(*
  The display vat: the translated declarations of the display, then the
  journaling shim, then the host loop (vatHost).

    display_prog = display_decs ++ shim_decs ++ host_decs ...

  This is the program that is compiled in the logic (../displayc) and run.
*)
Theory displayProg
Ancestors
  displayTrans vatProg vatHostProg
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "displayTrans";

val st = get_ml_prog_state ();

(* everything the translator declared, std_prelude included *)
Definition display_decs_def:
  display_decs = ^(get_prog st)
End

Definition display_prog_def:
  display_prog = host_prog display_decs «dturn_str» «dinit_st» «dboot_str»
End

(* the translator's account of running display_decs from the initial state *)
Theorem display_decs_Decls =
  get_Decls_thm st |> REWRITE_RULE [GSYM display_decs_def];

Theorem display_prog_eq =
  “display_prog”
  |> (REWR_CONV display_prog_def THENC REWR_CONV host_prog_def);
