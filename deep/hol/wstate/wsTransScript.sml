(*
  The state worker's resident as CakeML declarations, by the translator.
  No basis library: the list functions it uses are translated here from
  their HOL definitions, on top of the translator's std_prelude.

  wres_turn_str is wres_turn on the 64-byte record as a string, with each
  message as a string. With wres_init_st and wres_boot these are the turn,
  initial state and boot output that vatHost's construction takes.
*)
Theory wsTrans
Ancestors
  liveState wsTurn mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition wbytes_str_def:
  wbytes_str (l : num list) = implode (MAP (\n. CHR (n MOD 256)) l)
End

Definition wres_turn_str_def:
  wres_turn_str st (r : mlstring) =
    (let p = wres_turn F st (MAP ORD (explode r)) in (FST p, MAP wbytes_str (SND p)))
End

(* The test-only twin that accepts every check. No theorem about the worker
   mentions it. *)
Definition wres_lax_turn_str_def:
  wres_lax_turn_str st (r : mlstring) =
    (let p = wres_turn T st (MAP ORD (explode r)) in (FST p, MAP wbytes_str (SND p)))
End

Definition wres_boot_def:
  wres_boot = ([] : mlstring list)
End

Definition wres_init_st_def:
  wres_init_st = wres_init
End

val _ = use_full_type_names := false;

(* lists *)
val _ = translate LENGTH;
val _ = translate APPEND;
val _ = translate REV_DEF;
val _ = translate REVERSE_REV;
val _ = translate MAP;
val _ = translate DROP_def;
val _ = translate ALOOKUP_def;
val _ = translate HD;

(* the worker's step, as in worker/liveStateServeScript.sml *)
val _ = translate aset_def;
val _ = translate icell0_def;
val _ = translate board_of_def;
val _ = translate law_of_def;
val _ = translate obj_of_def;
val _ = translate wopt_def;
val _ = translate wcur_def;
val _ = translate ecur_def;
val _ = translate ebit_def;
val _ = translate wcell_def;
val _ = translate interactionNetTheory.iinstall_def;
val _ = translate interactionNetTheory.iadmits_def;
val _ = translate regraftGuardTheory.set_policy_def;
val _ = translate regraftGuardTheory.regraft_decision_def;
val _ = translate ws_bind_def;
val _ = translate ws_mail_def;
val _ = translate ws_read_def;
val _ = translate ws_restore_def;
val _ = translate ws_law_def;
val _ = translate ws_lawread_def;
val _ = translate ws_regraft_def;
val _ = translate ws_objread_def;
val _ = translate wlive_def;
val _ = translate ws_claim_def;
val _ = translate ws_turn_def;

(* HD is applied only to a list whose length was just checked to be 1. *)
Theorem ws_turn_side_thm[local]:
  !lax st args. ws_turn_side lax st args
Proof
  rw[fetch "-" "ws_turn_side_def",fetch "-" "hd_side_def"] >> gvs[LENGTH_EQ_NUM_compute]
QED
val _ = update_precondition ws_turn_side_thm;
val _ = translate ws_ownread_def;
val _ = translate ws_lawset_def;
val _ = translate ws_objset_def;
val _ = translate ws_ownset_def;
val _ = translate ws_install_def;
val _ = translate ws_load_def;
val _ = translate ws_frame_def;
val _ = translate ws_cut_def;
val _ = translate ws_unframe_def;
val _ = translate ws_cellreq_def;
val _ = translate ws_lawreq_def;
val _ = translate ws_objreq_def;
val _ = translate ws_ownreq_def;
val _ = translate ws_image_def;
val _ = translate ws_step_def;
val _ = translate ws_init_def;

(* the resident *)
val _ = translate wdigits_def;
val _ = translate wshow_def;
val _ = translate wpush_def;
val _ = translate wnums_def;
val _ = translate wparse_def;
val _ = translate wline_def;
val _ = translate wcut_def;
val _ = translate wfeed_def;
val _ = translate wnth_def;
val _ = translate wbuf_of_def;
val _ = translate waddr_def;
val _ = translate wres_turn_def;
val _ = translate wres_init_def;
val _ = translate wbytes_str_def;
val turn_cert = translate wres_turn_str_def;
val lax_cert = translate wres_lax_turn_str_def;
val boot_cert = translate wres_boot_def;
val init_cert = translate wres_init_st_def;

(* The host construction needs a total turn, so the build fails if any
   translated function kept a precondition. *)
val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "wres_turn_str kept a precondition";

Theorem wres_turn_str_cert = turn_cert;
Theorem wres_lax_turn_str_cert = lax_cert;
Theorem wres_boot_cert = boot_cert;
Theorem wres_init_st_cert = init_cert;
