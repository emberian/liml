(*
  The state worker as a resident of the vat.

  wres_turn takes one 64-byte record (as naturals) and returns the messages to
  emit. A record is [1; sender; index low; index high; len; len bytes; pad]:
  the next len bytes of the sender's request text. Request text is the
  worker's line protocol: decimal words, each followed by a space, a newline
  after each request. A request may span records; the resident keeps each
  sender's unfinished line. Every finished line is one call of ws_step, and
  its reply is one message whose first byte is the sender.

  ws_vat_replies: however a sender cuts its request lines into records, the
  messages are the replies of ws_run to those requests.
*)
Theory wsTurn
Ancestors
  arithmetic list rich_list pair option alist liveState

(* ---- decimal words ---- *)

Definition wdigits_def:
  wdigits (n:num) = if n < 10 then [48 + n] else wdigits (n DIV 10) ++ [48 + n MOD 10]
End

Definition wshow_def:
  wshow [] = [] /\
  wshow ((n:num)::ns) = wdigits n ++ [32n] ++ wshow ns
End

Definition wpush_def:
  wpush NONE acc = acc /\
  wpush (SOME (n:num)) acc = n::acc
End

Definition wnums_def:
  wnums [] cur acc = SOME (REVERSE (wpush cur acc)) /\
  wnums ((c:num)::cs) cur acc =
    if c = 32 then wnums cs NONE (wpush cur acc)
    else if 48 <= c /\ c < 58 then
      wnums cs (SOME (10 * (case cur of NONE => 0 | SOME n => n) + (c - 48))) acc
    else NONE
End

Definition wparse_def:
  wparse cs = wnums cs NONE []
End

Theorem wnums_digits:
  !n cs acc. wnums (wdigits n ++ cs) NONE acc = wnums cs (SOME n) acc
Proof
  completeInduct_on `n` >> rpt gen_tac >> simp[Once wdigits_def] >> rw[]
  >- simp[wnums_def] >>
  first_x_assum (qspec_then `n DIV 10` mp_tac) >>
  impl_tac >- simp[DIV_LT_X] >> strip_tac >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> asm_rewrite_tac[] >>
  `n MOD 10 < 10` by simp[] >>
  `10 * (n DIV 10) + n MOD 10 = n` by
    (qspec_then `10` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `n` mp_tac) >> simp[]) >>
  simp[wnums_def]
QED

(* The resident reads back exactly the words a sender writes in this form. *)
Theorem wparse_show:
  !ns. wparse (wshow ns) = SOME ns
Proof
  `!ns acc. wnums (wshow ns) NONE acc = SOME (REVERSE acc ++ ns)` suffices_by
    simp[wparse_def] >>
  Induct >> simp[wshow_def,wnums_def,wpush_def] >> rpt gen_tac >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[wnums_digits,wnums_def,wpush_def]
QED

Theorem wdigits_clean:
  !n. EVERY (\c. c <> 10) (wdigits n)
Proof
  completeInduct_on `n` >> simp[Once wdigits_def] >> rw[] >>
  first_x_assum irule >> simp[DIV_LT_X]
QED

Theorem wshow_clean:
  !ns. EVERY (\c. c <> 10) (wshow ns)
Proof
  Induct >> simp[wshow_def,wdigits_clean]
QED

(* ---- lines ---- *)

Definition wline_def:
  wline st cs =
    case wparse cs of
      NONE => (st, wshow [2])
    | SOME xs => (FST (ws_step F st xs), wshow (SND (ws_step F st xs)))
End

(* The text before the first newline, and the text after it. *)
Definition wcut_def:
  wcut [] = NONE /\
  wcut ((c:num)::cs) =
    if c = 10 then SOME ([],cs) else
    case wcut cs of NONE => NONE | SOME p => SOME (c::FST p, SND p)
End

Theorem wcut_length:
  !cs p. wcut cs = SOME p ==> LENGTH (SND p) < LENGTH cs
Proof
  Induct >> rw[wcut_def] >> gvs[AllCaseEqs()] >> res_tac >> simp[]
QED

(* Run every finished line; return the new state, the replies and the
   unfinished rest. *)
Definition wfeed_def:
  wfeed st cs =
    case wcut cs of
      NONE => (st,[],cs)
    | SOME p =>
        (let a = wline st (FST p) in
         let q = wfeed (FST a) (SND p) in
           (FST q, SND a :: FST (SND q), SND (SND q)))
Termination
  WF_REL_TAC `measure (LENGTH o SND)` >> rw[] >> imp_res_tac wcut_length >> gvs[]
End

Theorem wcut_append:
  !a p b. wcut a = SOME p ==> wcut (a ++ b) = SOME (FST p, SND p ++ b)
Proof
  Induct >> rw[wcut_def] >> gvs[AllCaseEqs()] >> res_tac >> simp[]
QED

Theorem wcut_line:
  !l r. EVERY (\c. c <> 10) l ==> wcut (l ++ 10::r) = SOME (l,r)
Proof
  Induct >> rw[wcut_def]
QED

(* Feeding text in two parts is feeding the first part, then the rest it
   left followed by the second part. *)
Theorem wfeed_append:
  !st a b.
    wfeed st (a ++ b) =
      (let q = wfeed st a in
       let q2 = wfeed (FST q) (SND (SND q) ++ b) in
         (FST q2, FST (SND q) ++ FST (SND q2), SND (SND q2)))
Proof
  recInduct wfeed_ind >> rpt strip_tac >>
  Cases_on `wcut cs`
  >- (`wfeed st cs = (st,[],cs)` by simp[Once wfeed_def] >> simp[]) >>
  gvs[] >>
  drule wcut_append >> disch_then (qspec_then `b` assume_tac) >>
  `wfeed st (cs ++ b) =
     (let a = wline st (FST x) in
      let q2 = wfeed (FST a) (SND x ++ b) in (FST q2, SND a :: FST (SND q2), SND (SND q2)))` by
    simp[Once wfeed_def] >>
  `wfeed st cs =
     (let a = wline st (FST x) in
      let q2 = wfeed (FST a) (SND x) in (FST q2, SND a :: FST (SND q2), SND (SND q2)))` by
    simp[Once wfeed_def] >>
  gvs[]
QED

Theorem wfeed_lines:
  !reqs st.
    wfeed st (FLAT (MAP (\r. wshow r ++ [10]) reqs)) =
      (ws_exec F st reqs, MAP wshow (ws_run F st reqs), [])
Proof
  Induct >- simp[Once wfeed_def,wcut_def,ws_exec_def,ws_run_def] >>
  rpt gen_tac >> simp[Once wfeed_def] >>
  REWRITE_TAC[GSYM APPEND_ASSOC,APPEND] >>
  simp[wcut_line,wshow_clean,wline_def,wparse_show,ws_exec_def,ws_run_def]
QED

(* ---- the resident ---- *)

Datatype:
  wres = <| wst : ws; wbuf : (num # num list) list |>
End

Definition wres_init_def:
  wres_init = <| wst := ws_init; wbuf := [] |>
End

Definition wnth_def:
  wnth (n:num) [] = 0n /\
  wnth n (x::xs) = if n = 0 then x else wnth (n - 1) xs
End

Definition wbuf_of_def:
  wbuf_of (s:num) buf = case ALOOKUP buf s of NONE => [] | SOME (a:num list) => a
End

Definition waddr_def:
  waddr (s:num) (out:num list) = s :: (out ++ [10])
End

Definition wres_turn_def:
  wres_turn st (r:num list) =
    (let s = wnth 1 r in
     let q = wfeed st.wst (wbuf_of s st.wbuf ++ FST (ws_cut (wnth 4 r) (DROP 5 r))) in
       (st with <| wst := FST q; wbuf := aset s (SND (SND q)) st.wbuf |>,
        MAP (waddr s) (FST (SND q))))
End

(* The record that carries the bytes d from sender s. *)
Definition wrec_def:
  wrec (s:num) (d:num list) = [1; s; 0; 0; LENGTH d] ++ d ++ REPLICATE (59 - LENGTH d) 0
End

Theorem wrec_length:
  LENGTH d <= 59 ==> LENGTH (wrec s d) = 64
Proof
  simp[wrec_def]
QED

Definition wouts_def:
  wouts st [] = [] /\
  wouts st (r::rs) = SND (wres_turn st r) ++ wouts (FST (wres_turn st r)) rs
End

Definition wstate_def:
  wstate st [] = st /\
  wstate st (r::rs) = wstate (FST (wres_turn st r)) rs
End

Theorem wres_turn_wrec:
  wres_turn st (wrec s d) =
    (let q = wfeed st.wst (wbuf_of s st.wbuf ++ d) in
       (st with <| wst := FST q; wbuf := aset s (SND (SND q)) st.wbuf |>,
        MAP (waddr s) (FST (SND q))))
Proof
  simp[wres_turn_def,wrec_def,wnth_def] >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[ws_cut_append]
QED

Theorem wcut_none:
  !cs. wcut cs = NONE <=> EVERY (\c. c <> 10) cs
Proof
  Induct >> rw[wcut_def] >> gvs[AllCaseEqs()]
QED

Theorem wfeed_clean:
  EVERY (\c. c <> 10) cs ==> wfeed st cs = (st,[],cs)
Proof
  strip_tac >> simp[Once wfeed_def] >> gvs[GSYM wcut_none]
QED

Theorem wfeed_rest_clean:
  !st cs. EVERY (\c. c <> 10) (SND (SND (wfeed st cs)))
Proof
  recInduct wfeed_ind >> rpt strip_tac >> simp[Once wfeed_def] >>
  Cases_on `wcut cs` >> gvs[wcut_none]
QED

Theorem wres_turn_parts:
  !parts st.
    EVERY (\c. c <> 10) (wbuf_of s st.wbuf) ==>
    wouts st (MAP (wrec s) parts) =
      MAP (waddr s) (FST (SND (wfeed st.wst (wbuf_of s st.wbuf ++ FLAT parts)))) /\
    (wstate st (MAP (wrec s) parts)).wst =
      FST (wfeed st.wst (wbuf_of s st.wbuf ++ FLAT parts)) /\
    wbuf_of s (wstate st (MAP (wrec s) parts)).wbuf =
      SND (SND (wfeed st.wst (wbuf_of s st.wbuf ++ FLAT parts)))
Proof
  Induct >- simp[wouts_def,wstate_def,wfeed_clean] >>
  rpt gen_tac >> strip_tac >> rename1 `c::rest` >>
  simp[wouts_def,wstate_def,wres_turn_wrec] >>
  qabbrev_tac `q = wfeed st.wst (wbuf_of s st.wbuf ++ c)` >>
  qabbrev_tac `st1 = <| wst := FST q; wbuf := aset s (SND (SND q)) st.wbuf |>` >>
  `st1.wst = FST q /\ wbuf_of s st1.wbuf = SND (SND q)` by simp[Abbr`st1`,wbuf_of_def] >>
  `EVERY (\c. c <> 10) (wbuf_of s st1.wbuf)` by simp[Abbr`q`,wfeed_rest_clean] >>
  first_x_assum drule >> strip_tac >>
  qspecl_then [`st.wst`,`wbuf_of s st.wbuf ++ c`,`FLAT rest`] mp_tac wfeed_append >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> asm_simp_tac (srw_ss()) [] >> simp[LET_THM]
QED

(* However a sender cuts its request lines into records, the messages the
   resident emits are the replies of ws_run to those requests, each addressed
   to the sender, and its worker state is the state after those requests. *)
Theorem ws_vat_replies:
  wbuf_of s st.wbuf = [] /\ FLAT parts = FLAT (MAP (\r. wshow r ++ [10]) reqs) ==>
  wouts st (MAP (wrec s) parts) = MAP (\rep. waddr s (wshow rep)) (ws_run F st.wst reqs) /\
  (wstate st (MAP (wrec s) parts)).wst = ws_exec F st.wst reqs /\
  wbuf_of s (wstate st (MAP (wrec s) parts)).wbuf = []
Proof
  strip_tac >>
  qspecl_then [`parts`,`st`] mp_tac wres_turn_parts >>
  simp[wfeed_lines,MAP_MAP_o,combinTheory.o_DEF]
QED
