(*
  The old counter (version 1) as CakeML declarations, by the translator, on
  top of std_prelude.  counter1_str is its turn on the 64-byte record as a
  string.  These declarations are a prefix of the upgraded counter's
  (counterUTrans extends this translation): the new binary carries the old
  code.
*)
Theory counter1Trans
Ancestors
  upgrade residents display mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition rbytes_def:
  rbytes (l : num list) = implode (MAP (λn. CHR (n MOD 256)) l)
End

(* a vat's turn on records, given its turn on numbers *)
Definition strturn_def:
  strturn t st (r : mlstring) =
    let (st1, outs) = t st (MAP ORD (explode r)) in (st1, MAP rbytes outs)
End

Definition counter1_str_def:
  counter1_str = strturn (coloured c1)
End

Definition counter1_init_def:
  counter1_init = (0n, cinit)
End

Definition counter1_boot_def:
  counter1_boot = [] : mlstring list
End

val _ = use_full_type_names := false;

val _ = translate LENGTH;
val _ = translate APPEND;
val _ = translate MAP;
val _ = translate TAKE_def;
val _ = translate arithmeticTheory.MAX_DEF;
val _ = translate digits_def;

val _ = translate feed_def;
val _ = translate coloured_def;

val _ = translate inj_def;
val _ = translate dec1_def;
val _ = translate kcode_def;
val _ = translate lbl_buttons_def;
val _ = translate lbl_asking_def;
val _ = translate lbl_refused_def;
val _ = translate lbl_by_def;
val _ = translate status1_def;
val _ = translate view1_def;
val _ = translate cupd_def;
val _ = translate ans1_def;
val _ = translate cstep_def;
val _ = translate c1_def;
val _ = translate cinit_def;
val _ = translate isup_def;

val _ = translate rbytes_def;
val _ = translate strturn_def;
val turn_cert = translate counter1_str_def;
val init_cert = translate counter1_init_def;
val boot_cert = translate counter1_boot_def;

val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "counter1_str kept a precondition";

Theorem counter1_str_cert = turn_cert;
Theorem counter1_init_cert = init_cert;
Theorem counter1_boot_cert = boot_cert;
