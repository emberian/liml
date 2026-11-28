(*
  The board's turn function as CakeML declarations, by the translator, on
  top of the translator's std_prelude (no basis library).

  board_turn_str is board_turn on the 64-byte record as a string, with each
  message it emits as a string: the turn, initial state and boot output that
  the host construction (deep/hol/host) takes.
*)
Theory boardTrans
Ancestors
  boardTurn mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition str_of_bytes_def:
  str_of_bytes (m:word8 list) = implode (MAP (λw. CHR (w2n w)) m)
End

Definition bytes_of_str_def:
  bytes_of_str (r:mlstring) = MAP (λc. n2w (ORD c) : word8) (explode r)
End

Definition board_turn_str_def:
  board_turn_str st (r:mlstring) =
    let (st1, outs) = board_turn st (bytes_of_str r) in
      (st1, MAP str_of_bytes outs)
End

Definition board_boot_def:
  board_boot = [] : mlstring list
End

Definition board_init_def:
  board_init = board_s0
End

val _ = use_full_type_names := false;

val _ = translate MAP;
val _ = translate APPEND;
val _ = translate REPLICATE;
val _ = translate board_s0_def;
val _ = translate board_null_def;
val _ = translate board_turn_def;
val _ = translate str_of_bytes_def;

(* CHR is applied to the number of a byte *)
Theorem str_of_bytes_side_thm[local]:
  ∀m. str_of_bytes_side m
Proof
  rw[fetch "-" "str_of_bytes_side_def"] >> simp[w2n_lt_256]
QED
val _ = update_precondition str_of_bytes_side_thm;

val _ = translate bytes_of_str_def;
val turn_cert = translate board_turn_str_def;
val boot_cert = translate board_boot_def;
val init_cert = translate board_init_def;

(* the host construction needs the turn to be total: fail the build if a
   precondition is left *)
val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``)))
                  (concl turn_cert))
        then () else raise Fail "board_turn_str kept a precondition";

Theorem board_turn_str_cert = turn_cert;
Theorem board_boot_cert = boot_cert;
Theorem board_init_cert = init_cert;
