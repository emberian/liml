(*
  The old keeper (version 1) as CakeML declarations.  keeperUTrans extends
  this translation, so the upgraded keeper's binary carries this code.
*)
Theory keeper1Trans
Ancestors
  counter1Trans upgrade residents mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition keeper1_str_def:
  keeper1_str = strturn (coloured kstep1)
End

Definition keeper1_init_def:
  keeper1_init = (0n, kinit)
End

Definition keeper1_boot_def:
  keeper1_boot = [] : mlstring list
End

val _ = use_full_type_names := false;

val _ = translate APPEND;
val _ = translate MAP;
val _ = translate arithmeticTheory.MAX_DEF;
val _ = translate feed_def;
val _ = translate coloured_def;
val _ = translate isup_def;
val _ = translate kinit_def;
val _ = translate kstep1_def;

val _ = translate rbytes_def;
val _ = translate strturn_def;
val turn_cert = translate keeper1_str_def;
val init_cert = translate keeper1_init_def;
val boot_cert = translate keeper1_boot_def;

val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "keeper1_str kept a precondition";

Theorem keeper1_str_cert = turn_cert;
Theorem keeper1_init_cert = init_cert;
Theorem keeper1_boot_cert = boot_cert;
