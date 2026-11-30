(*
  The upgraded counter as CakeML declarations: the old counter's
  declarations (counter1Trans) followed by version 2 and the versioned turn
  of upgradeScript.  counteru_str is the turn of the binary that replaces
  the running counter.
*)
Theory counterUTrans
Ancestors
  counter1Trans upgrade residents
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "counter1Trans";

Definition counteru_str_def:
  counteru_str = strturn (coloured cup)
End

Definition counteru_init_def:
  counteru_init =
    (0n, Old cinit [] : (unit cst, num cst, num # num # num list) vst)
End

Definition counteru_boot_def:
  counteru_boot = [] : mlstring list
End

val _ = use_full_type_names := false;

val _ = translate FILTER;
val _ = translate dec2_def;
val _ = translate view2_def;
val _ = translate ans2_def;
val _ = translate c2_def;
val _ = translate cmig_def;
val _ = translate ckeep_def;
val _ = translate vturn_def;
val _ = translate cup_def;

val turn_cert = translate counteru_str_def;
val init_cert = translate counteru_init_def;
val boot_cert = translate counteru_boot_def;

fun total name th =
  if null (hyp th) andalso
     not (can (find_term (can (match_term ``PRECONDITION x``))) (concl th))
  then () else raise Fail (name ^ " kept a precondition");
val _ = total "counteru_str" turn_cert;

Theorem counteru_str_cert = turn_cert;
Theorem counteru_init_cert = init_cert;
Theorem counteru_boot_cert = boot_cert;
