(*
  The lax twin of the upgraded counter: the same declarations, and a turn
  that keeps none of the records the old code could not read.  It is the
  tooth of the demonstration: a reply that reached the old counter before
  its upgrade is lost.
*)
Theory counterLTrans
Ancestors
  counterUTrans upgrade residents
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "counterUTrans";

Definition counterl_str_def:
  counterl_str = strturn (coloured cup_lax)
End

val _ = use_full_type_names := false;

val _ = translate cup_lax_def;
val lax_cert = translate counterl_str_def;

val _ = if null (hyp lax_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl lax_cert))
        then () else raise Fail "counterl_str kept a precondition";

Theorem counterl_str_cert = lax_cert;
