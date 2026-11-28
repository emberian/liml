(*
  The display's turn function as CakeML declarations, by the translator.
  No basis library: the list functions the display uses are translated
  here from their HOL definitions, on top of the translator's std_prelude.

  dturn_str is dturn on the 64-byte record as a string, with each message
  it emits as a string; these are the turn, initial state and boot output
  that vatHost's construction takes.
*)
Theory displayTrans
Ancestors
  display mlstring ml_translator std_prelude
Libs
  preamble ml_translatorLib ml_progLib

val _ = translation_extends "std_prelude";

Definition bytes_str_def:
  bytes_str (l : num list) = implode (MAP (λn. CHR (n MOD 256)) l)
End

Definition dturn_str_def:
  dturn_str st (r : mlstring) =
    let (st1,outs) = dturn st (MAP ORD (explode r)) in
      (st1, MAP bytes_str outs)
End

Definition dboot_str_def:
  dboot_str = MAP bytes_str dboot
End

Definition dinit_st_def:
  dinit_st = dinit
End

val _ = use_full_type_names := false;

(* MEM is set membership in HOL; the translator's MEMBER is the list search *)
fun tr th = translate (REWRITE_RULE [MEMBER_INTRO] th);

(* lists *)
val _ = translate LENGTH;
val _ = translate APPEND;
val _ = translate REV_DEF;
val _ = translate REVERSE_REV;
val _ = translate MAP;
val _ = translate FILTER;
val _ = translate MEMBER_def;
val _ = translate FLAT;
val _ = translate FOLDR;
val _ = translate NULL;
val _ = translate TAKE_def;
val _ = translate DROP_def;
val _ = translate REPLICATE;
val _ = translate EXISTS_DEF;
val _ = translate ALOOKUP_def;

(* the wire: interactionNet's own admission and install *)
val _ = translate interactionNetTheory.iadmits_def;
val _ = translate interactionNetTheory.iinstall_def;
val _ = translate interactionNetTheory.ireceive_def;

(* the display, in the order of deep/hol/display/displayScript.sml *)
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
val _ = tr screen_out_def;
val _ = tr nums_def;
val _ = tr mouse_def;
val _ = tr tty_feed_def;
val _ = tr padr_def;
val _ = tr row_of_def;
val _ = tr butlast_def;
val _ = tr lbl_resident_def;
val _ = tr lbl_clicks_def;
val _ = tr lbl_wired_def;
val _ = tr lbl_prompt_def;
val _ = tr res_view_def;
val _ = tr res_step_def;
val _ = tr tsub_def;
val _ = tr find_s_def;
val _ = tr aset_def;
val _ = tr set_scene_def;
val _ = tr move_s_def;
val _ = tr raise_s_def;
val _ = tr receive_s_def;
val _ = tr install_s_def;
val _ = tr route_def;
val _ = tr handle_event_def;
val _ = tr apply_cmsg_def;
val _ = tr apply_all_def;
val _ = tr enc_ev_def;
val _ = tr drain_def;

(* the translator's induction for drain (fuel goes down by one) *)
Theorem drain_ind_thm[local]:
  drain_ind
Proof
  once_rewrite_tac [fetch "-" "drain_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac (fetch "display" "drain_ind")
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD, MEMBER_INTRO, ADD1]
  \\ first_x_assum irule \\ simp[] \\ metis_tac[]
QED
val _ = drain_ind_thm |> update_precondition;
val _ = tr settle_def;
val _ = tr step_events_def;
val _ = tr feed_bytes_def;
val _ = tr dturn_body_def;
val _ = tr dturn_def;
val _ = tr wire0_def;
val _ = tr surf0_def;
val _ = tr lbl_title_def;
val _ = tr lbl_note_def;
val _ = tr note_view_def;
val _ = tr res0_def;
val _ = tr scene0_def;
val _ = tr dinit_def;
val _ = tr lbl_setup_def;
val _ = tr dboot_def;

val _ = tr bytes_str_def;
val turn_cert = translate dturn_str_def;
val boot_cert = translate dboot_str_def;
val init_cert = translate dinit_st_def;

(* Which translated functions kept a precondition?  The host construction
   needs the turn to be total, so the build fails if any did. *)
val _ = if null (hyp turn_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl turn_cert))
        then () else raise Fail "dturn_str kept a precondition";

Theorem dturn_str_cert = turn_cert;
Theorem dboot_str_cert = boot_cert;
Theorem dinit_st_cert = init_cert;
