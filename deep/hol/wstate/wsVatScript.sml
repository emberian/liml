(*
  The state worker as a vat: its translated resident, then the journaling
  shim, then the host loop (vatHost).

    ws_vat_prog = ws_vat_decs ++ shim_decs ++ host_decs ...

  ws_vat_host_tree: the interaction tree of that program is the journaling
  vat whose resident is wres_turn_str. In that tree the messages of a turn
  are emitted before the next record is asked for, so a reply precedes the
  next request by the shape of the tree and not by a convention of the
  client.

  ws_vat_serves: on a journal that carries a sender's request lines, cut
  into records in any way, the machine's output is the replies of ws_run.
  So ws_threading, the wire_* theorems and wire_resume_replies, which are
  about ws_run and ws_exec, are about what this program emits, and vatNode's
  crash refinement and T1's resume by replay are about the same program.
*)
Theory wsVat
Ancestors
  mlstring ml_translator ml_prog std_prelude itree_semantics words
  liveState wsTurn wsTrans vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "wsTrans";

Definition ws_vat_decs_def:
  ws_vat_decs = ^(vatHostLib.current_prog ())
End

Definition ws_vat_prog_def:
  ws_vat_prog = host_prog ws_vat_decs «wres_turn_str» «wres_init_st» «wres_boot»
End

val ws = vatHostLib.host_prog_thms
  { tn = “«wres_turn_str»”, inn = “«wres_init_st»”, bn = “«wres_boot»”,
    turn_cert = wres_turn_str_cert, init_cert = wres_init_st_cert,
    boot_cert = wres_boot_cert, prog_def = SOME ws_vat_decs_def };

Theorem ws_vat_host_tree =
  REWRITE_RULE [GSYM ws_vat_prog_def] (#host_tree ws)

Theorem ws_vat_vat_tree =
  REWRITE_RULE [GSYM ws_vat_prog_def] (#vat_tree ws)

Theorem ws_vat_mrun =
  REWRITE_RULE [GSYM ws_vat_prog_def] (#mrun ws)

(* The accept-everything twin, for tests/always_accept.py only. *)
Definition ws_lax_vat_prog_def:
  ws_lax_vat_prog =
    host_prog ws_vat_decs «wres_lax_turn_str» «wres_init_st» «wres_boot»
End

(* ---- strings and bytes ---- *)

Theorem rec_str_words:
  MAP ORD (explode (rec_str r)) = MAP w2n r
Proof
  simp[rec_str_def,MAP_MAP_o,combinTheory.o_DEF,ORD_CHR,w2n_lt_256] >>
  irule MAP_CONG >> rw[] >> irule ORD_CHR_RWT >>
  qspec_then `x` mp_tac w2n_lt_256 >> simp[]
QED

Theorem str_bytes_words:
  str_bytes (wbytes_str l) = MAP n2w l
Proof
  simp[str_bytes_def,wbytes_str_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> rw[] >>
  `x MOD 256 < 256` by simp[] >> simp[ORD_CHR_RWT] >>
  `dimword (:8) = 256` by EVAL_TAC >>
  metis_tac[n2w_mod]
QED

Theorem run_outs_words:
  !J st. run_outs wres_turn_str st J = MAP (MAP n2w) (wouts F st (MAP (MAP w2n) J))
Proof
  Induct >> simp[run_outs_def,wouts_def,wres_turn_str_def,rec_str_words,
                 MAP_MAP_o,combinTheory.o_DEF,str_bytes_words] >>
  rw[] >> irule MAP_CONG >> simp[]
QED

Theorem run_state_words:
  !J st. run_state wres_turn_str st J = wstate F st (MAP (MAP w2n) J)
Proof
  Induct >> simp[run_state_def,wstate_def,wres_turn_str_def,rec_str_words]
QED

(* ---- the journal that carries a sender's request text ---- *)

Definition wjournal_def:
  wjournal (s:num) parts = MAP (\d. MAP n2w (wrec s d) : word8 list) parts
End

Theorem wdigits_small:
  !n. EVERY (\c. c < 256) (wdigits n)
Proof
  completeInduct_on `n` >> simp[Once wdigits_def] >> rw[] >>
  `n MOD 10 < 10` by simp[] >> simp[] >>
  first_x_assum irule >> simp[DIV_LT_X]
QED

Theorem wshow_small:
  !ns. EVERY (\c. c < 256) (wshow ns)
Proof
  Induct >> simp[wshow_def,wdigits_small]
QED

Theorem small_words:
  !l. EVERY (\c. c < 256) l ==> MAP w2n (MAP n2w l : word8 list) = l
Proof
  Induct >> rw[] >> `dimword (:8) = 256` by EVAL_TAC >> simp[]
QED

Theorem wrec_words:
  s < 256 /\ LENGTH d <= 59 /\ EVERY (\c. c < 256) d ==>
  MAP w2n (MAP n2w (wrec s d) : word8 list) = wrec s d
Proof
  strip_tac >> irule small_words >>
  simp[wrec_def,EVERY_REPLICATE]
QED

Theorem wjournal_ok:
  EVERY (\d. LENGTH d <= 59) parts ==> EVERY rec_ok (wjournal s parts)
Proof
  simp[wjournal_def,EVERY_MAP,rec_ok_def] >> rw[EVERY_MEM] >> res_tac >>
  simp[wrec_length] >> simp[wrec_def]
QED

Theorem wjournal_words:
  s < 256 /\ EVERY (\d. LENGTH d <= 59) parts /\ EVERY (EVERY (\c. c < 256)) parts ==>
  MAP (MAP w2n) (wjournal s parts) = MAP (wrec s) parts
Proof
  strip_tac >> simp[wjournal_def,MAP_MAP_o] >>
  irule MAP_CONG >> rw[] >>
  `MAP w2n (MAP n2w (wrec s x) : word8 list) = wrec s x` suffices_by
    simp[MAP_MAP_o] >>
  irule wrec_words >> gvs[EVERY_MEM] >> metis_tac[]
QED

(* The program that runs: given a journal of records that carry the request
   lines of reqs from sender s, cut into pieces of at most 59 bytes in any
   way, the sequential machine emits exactly the replies of ws_run, each
   addressed to s, and is then the vat whose worker state is ws_exec of
   those requests. *)
Theorem ws_vat_serves:
  s < 256 /\ EVERY (\d. LENGTH d <= 59) parts /\
  FLAT parts = FLAT (MAP (\r. wshow r ++ [10]) reqs) ==>
  ?t' st'.
    mrun (itree_semantics ws_vat_prog) (wjournal s parts)
      (MAP (\rep. MAP n2w (waddr s (wshow rep))) (ws_run F ws_init reqs)) t' /\
    host_tree wres_turn_str st' [] t' /\
    st'.wst = ws_exec F ws_init reqs /\ wbuf_of s st'.wbuf = []
Proof
  strip_tac >>
  `EVERY (\c. c < 256) (FLAT parts)` by
    (asm_rewrite_tac[] >> simp[EVERY_FLAT,EVERY_MAP,wshow_small]) >>
  `EVERY (EVERY (\c. c < 256)) parts` by gvs[EVERY_FLAT] >>
  drule_all wjournal_words >> strip_tac >>
  drule wjournal_ok >> disch_then (qspec_then `s` assume_tac) >>
  qspec_then `wjournal s parts` mp_tac (CONJUNCT2 ws_vat_mrun) >>
  simp[run_outs_words,run_state_words,wres_boot_def,wres_init_st_def] >>
  qspecl_then [`wres_init`,`s`,`reqs`,`parts`,`F`] mp_tac
    (Q.GENL [`st`,`s`,`reqs`,`parts`,`lax`] ws_vat_replies) >>
  impl_tac >- simp[wres_init_def,wbuf_of_def] >>
  strip_tac >> simp[MAP_MAP_o,combinTheory.o_DEF] >>
  strip_tac >> first_assum (irule_at Any) >> gvs[wres_init_def]
QED

(* One node with a durable journal, live inputs and crashes at any step:
   every incarnation's output is a prefix of the resident folded over a
   prefix of the journal. *)
Theorem ws_vat_crash_refinement =
  MATCH_MP (GEN_ALL host_tree_crash_refinement
              |> SIMP_RULE std_ss [GSYM AND_IMP_INTRO]) ws_vat_host_tree
  |> SIMP_RULE std_ss [run_outs_words]
