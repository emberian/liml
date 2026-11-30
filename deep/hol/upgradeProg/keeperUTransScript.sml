(*
  The upgraded keeper: the old keeper's declarations, then version 2 and
  the versioned turn.  Its upgrade is not conservative (it answers an
  addition By 2), so where its upgrade record sits in its journal matters
  (residents: keeper_position_matters).
*)
Theory keeperUTrans
Ancestors
  keeper1Trans upgrade residents
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "keeper1Trans";

Definition keeperu_str_def:
  keeperu_str = strturn (coloured kup)
End

Definition keeperu_init_def:
  keeperu_init =
    (0n, Old kinit [] : (kst, kst, num # num # num list) vst)
End

Definition keeperu_boot_def:
  keeperu_boot = [] : mlstring list
End

val _ = use_full_type_names := false;

val _ = translate kstep2_def;
val _ = translate vturn_def;
val _ = translate kup_def;

val turn_cert = translate keeperu_str_def;
val init_cert = translate keeperu_init_def;
val boot_cert = translate keeperu_boot_def;

val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "keeperu_str kept a precondition";

Theorem keeperu_str_cert = turn_cert;
Theorem keeperu_init_cert = init_cert;
Theorem keeperu_boot_cert = boot_cert;
