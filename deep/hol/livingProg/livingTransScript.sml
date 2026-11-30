(*
  The living display's turn function as CakeML declarations, by the
  translator, on top of the translator's std_prelude (no basis library).
  The worker's step (hol/liveState) and the display's compositing and
  terminal functions (deep/hol/display) are translated from their HOL
  definitions here, in the order they depend on each other.

  lturn_str is lturn on the 64-byte record as a string, with each message
  as a string: the turn, initial state and boot output that the host
  construction (deep/hol/host) takes.
*)
Theory livingTrans
Ancestors
  living display liveState mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition lbytes_str_def:
  lbytes_str (l : num list) = implode (MAP (λn. CHR (n MOD 256)) l)
End

Definition lturn_str_def:
  lturn_str st (r : mlstring) =
    let (st1,outs) = lturn st (MAP ORD (explode r)) in
      (st1, MAP lbytes_str outs)
End

Definition lboot_str_def:
  lboot_str = ([] : mlstring list)
End

Definition linit_st_def:
  linit_st = linit
End

val _ = use_full_type_names := false;

fun tr th = translate (REWRITE_RULE [MEMBER_INTRO] th);

(* lists and numbers *)
val _ = translate LENGTH;
val _ = translate APPEND;
val _ = translate REV_DEF;
val _ = translate REVERSE_REV;
val _ = translate MAP;
val _ = translate FILTER;
val _ = translate MEMBER_def;
val _ = translate FLAT;
val _ = translate FOLDL;
val _ = translate FOLDR;
val _ = translate NULL;
val _ = translate TAKE_def;
val _ = translate DROP_def;
val _ = translate REPLICATE;
val _ = translate EXISTS_DEF;
val _ = translate ALOOKUP_def;
val _ = translate HD;
val _ = translate OPTION_MAP_DEF;
val _ = translate MAX_DEF;
val _ = translate MIN_DEF;

(* the worker's step, as in deep/hol/wstate/wsTransScript.sml *)
val _ = translate liveStateTheory.aset_def;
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

(* the display's compositing, damage and terminal functions *)
val _ = tr cnth_def;
val _ = tr in_rect_def;
val _ = tr rect_of_def;
val _ = tr tile_def;

(* the two subtractions in tile are inside the surface's rectangle *)
Theorem tile_side_thm[local]:
  ∀s p. tile_side s p
Proof
  rw[fetch "-" "tile_side_def"] >> gvs[in_rect_def, rect_of_def]
QED
val _ = update_precondition tile_side_thm;
val _ = tr top_at_def;
val _ = tr blit_row_def;
val _ = tr blit_rows_def;
val _ = tr blit_def;
val _ = tr blank_def;
val _ = tr compose_def;
val _ = tr pix_def;
val _ = tr in_rects_def;
val _ = tr changed_def;
val _ = tr common_def;
val _ = tr damage_def;
val _ = tr patch_row_def;
val _ = tr patch_rows_def;
val _ = tr redraw_def;
val _ = tr diff_row_def;
val _ = tr diff_rows_def;
val _ = tr digits_def;
val _ = tr render_op_def;
val _ = tr render_def;
val _ = tr nums_def;
val _ = tr mouse_def;
val _ = tr tty_feed_def;
val _ = tr padr_def;
val _ = tr butlast_def;
val _ = tr tsub_def;
val _ = tr lbl_resident_def;
val _ = tr lbl_clicks_def;
val _ = tr lbl_wired_def;
val _ = tr lbl_prompt_def;
val _ = tr lbl_setup_def;

(* the living display, in the order of livingScript.sml *)
val _ = tr lnth_def;
val _ = tr cbyte_def;
val _ = tr lmsg_def;
val _ = tr rows_of_def;
val _ = tr cell_of_def;
val _ = tr view_of_def;
val _ = tr vcell_def;
val _ = tr surf_of_def;
val _ = tr scene_of_def;
val _ = tr reframe_def;
val _ = tr wcall_def;
val _ = tr find_g_def;
val _ = tr gmove_def;
val _ = tr graise_def;
val _ = tr granted_def;
val _ = tr lroute_def;
val _ = tr revoked_of_def;
val _ = tr grant_all_def;
val _ = tr lhandle_def;
val _ = tr lsteps_def;
val _ = tr lfeed_def;
val _ = tr cur_of_def;
val _ = tr cupdate_def;
val _ = tr crewire_def;
val _ = tr cturn_def;
val _ = tr cscreen_def;
val _ = tr lbl_ltitle_def;
val _ = tr lbl_clock_def;
val _ = tr lbl_ticks_def;
val _ = tr lbl_fed_def;
val _ = tr lbl_feed_def;
val _ = tr lbl_plus_def;
val _ = tr lbl_sent_def;
val _ = tr lbl_lnote_def;
val _ = tr lbl_pay_def;
val _ = tr lbl_paysent_def;
val _ = tr lbl_held_def;
val _ = tr lbl_released_def;
val _ = tr geoms0_def;
val _ = tr wired_def;
val _ = tr note_value_def;
val _ = tr statics_def;
val _ = tr boot_calls_def;
val _ = tr cconfig_def;
val _ = tr cinit_def;
val _ = tr two_def;
val _ = tr rvalue_def;
val _ = tr rupd_def;
val _ = tr rturn_def;
val _ = tr rinit_def;
val _ = tr linit_def;
val _ = tr lconfig_def;
val _ = tr lturn_def;

val _ = tr lbytes_str_def;
val turn_cert = translate lturn_str_def;
val boot_cert = translate lboot_str_def;
val init_cert = translate linit_st_def;

(* The host construction needs the turn to be total: the build fails if any
   translated function kept a precondition. *)
val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "lturn_str kept a precondition";

Theorem lturn_str_cert = turn_cert;
Theorem lboot_str_cert = boot_cert;
Theorem linit_st_cert = init_cert;
