(*
  The worker's line protocol and its serving loop.

  A request is one line of decimal naturals. ws_line parses it, advances the
  state with ws_step and formats the reply. serve reads standard input one
  line at a time, keeps the state in its argument and prints each reply
  before it reads the next line.
*)
Theory liveStateServe
Ancestors
  liveState mlstring mlint TextIOProof cfApp basis_ffi
Libs
  preamble basis

val _ = translation_extends "basisProg";

Definition ws_nums_def:
  ws_nums [] = SOME [] /\
  ws_nums (t::ts) =
    case fromNatString t of
      NONE => NONE
    | SOME (n:num) => (case ws_nums ts of NONE => NONE | SOME ns => SOME (n::ns))
End

Definition ws_sep_def:
  ws_sep c <=> c = #" " \/ c = #"\n"
End

Definition ws_parse_def:
  ws_parse line = ws_nums (tokens ws_sep line)
End

(* Every word is followed by one space; the line ends with a newline. *)
Definition ws_show_def:
  ws_show [] = strlit "\n" /\
  ws_show ((n:num)::ns) = strcat (num_to_str n) (strcat (toString #" ") (ws_show ns))
End

Theorem tokens_num_to_str[local]:
  tokens ws_sep (num_to_str n) = [num_to_str n]
Proof
  simp[TOKENS_eq_tokens_sym] >> Cases_on `num_to_str n` >>
  imp_res_tac num_to_str_every >> imp_res_tac num_to_str_not_nil >> simp[] >>
  `EVERY ($~ o ws_sep) s` by (
    fs[EVERY_MEM,ws_sep_def] >> rpt strip_tac >> gvs[] >> res_tac >> fs[]) >>
  drule TOKENS_unchanged >> simp[NULL_EQ]
QED

(* The worker reads back exactly the words a host writes in this format. *)
Theorem ws_parse_show:
  !ns. ws_parse (ws_show ns) = SOME ns
Proof
  Induct >- EVAL_TAC >> rw[ws_show_def,ws_parse_def] >>
  simp[strcat_assoc] >> `ws_sep #" "` by EVAL_TAC >>
  drule tokens_append >> simp[] >> disch_then kall_tac >>
  gvs[tokens_num_to_str,ws_nums_def,ws_parse_def]
QED

(* An unreadable line is answered with 2 and leaves the state alone. *)
Definition ws_line_def:
  ws_line lax st line =
    case ws_parse line of
      NONE => (st, ws_show [2])
    | SOME xs => (case ws_step lax st xs of (st1,reply) => (st1, ws_show reply))
End

Definition ws_outs_def:
  ws_outs lax st [] = [] /\
  ws_outs lax st (line::rest) =
    SND (ws_line lax st line) :: ws_outs lax (FST (ws_line lax st line)) rest
End

(* On well-formed request lines the line protocol is the packet protocol. *)
Theorem ws_outs_show:
  !reqs st. ws_outs lax st (MAP ws_show reqs) = MAP ws_show (ws_run lax st reqs)
Proof
  Induct >> simp[ws_outs_def,ws_run_def,ws_line_def,ws_parse_show] >> rpt gen_tac >>
  Cases_on `ws_step lax st h` >> simp[]
QED

val fields_next = prove(
  ``!l rest. EVERY (\x. x <> c) l ==> FIELDS ($= c) (l ++ c::rest) = l :: FIELDS ($= c) rest``,
  Cases >> rw[] >> simp[Once FIELDS_def, SPLITP, SPLITP_APPEND, o_DEF] >>
  rw[] >> gvs[SPLITP_EVERY, EXISTS_MEM, EVERY_MEM, SPLITP, NULL_EQ] >>
  TRY (qmatch_goalsub_abbrev_tac `SPLITP P t` >> `SPLITP P t = (t,[])` by (irule SPLITP_EVERY >> gvs[EVERY_MEM,Abbr`P`]) >> gvs[]) >> metis_tac[]);
val fields_lines = prove(
  ``!body. EVERY (EVERY (\x. x <> c)) body ==>
      FIELDS ($= c) (FLAT (MAP (\l. l ++ [c]) body)) = body ++ [[]]``,
  Induct >> rw[FIELDS_def] >>
  `!rest. FIELDS ($= c) (h ++ [c] ++ rest) = h :: FIELDS ($= c) rest` by (
     rw[] >> drule fields_next >> disch_then (qspec_then `rest` mp_tac) >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  gvs[]);
val chr_thm = EVAL ``explode (toString (c:char))``;
Definition ws_body_def:
  ws_body ns = FLAT (MAP (\n. explode (num_to_str n) ++ " ") ns)
End
val show_body = prove(
  ``!ns. explode (ws_show ns) = ws_body ns ++ "\n"``,
  Induct >- EVAL_TAC >> gvs[ws_show_def, ws_body_def, strcat_thm, chr_thm]);
val digits_clean = prove(
  ``!n. EVERY (\x. x <> #"\n") (explode (num_to_str n))``,
  gen_tac >> Cases_on `num_to_str n` >> imp_res_tac num_to_str_every >>
  fs[EVERY_MEM] >> rpt strip_tac >> gvs[] >> res_tac >> fs[]);
val body_clean = prove(
  ``!ns. EVERY (\x. x <> #"\n") (ws_body ns)``,
  Induct >> gvs[ws_body_def, digits_clean]);
val concat_show = prove(
  ``!reqs. explode (concat (MAP ws_show reqs)) = FLAT (MAP (\l. l ++ [#"\n"]) (MAP ws_body reqs))``,
  Induct >- EVAL_TAC >> gvs[concat_cons, strcat_thm, show_body]);
val show_alt = prove(
  ``!x. implode (ws_body x) ^ toString #"\n" = ws_show x``,
  gen_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM implode_explode))) >>
  simp[strcat_thm, chr_thm] >> simp[GSYM show_body]);

(* Standard input made of request lines splits back into exactly those lines. *)
Theorem ws_lines_show:
  !reqs. lines_of_gen #"\n" (concat (MAP ws_show reqs)) = MAP ws_show reqs
Proof
  rw[lines_of_gen_def, splitlines_at_def, concat_show] >>
  `EVERY (EVERY (\x. x <> #"\n")) (MAP ws_body reqs)` by simp[EVERY_MAP, body_clean] >>
  drule fields_lines >> strip_tac >> gvs[] >>
  simp[FRONT_APPEND, MAP_MAP_o, o_DEF, show_alt] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

val _ = use_full_type_names := false;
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
  rw[fetch "-" "ws_turn_side_def"] >> CCONTR_TAC >> gvs[]
QED
val turn_cert = update_precondition ws_turn_side_thm;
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
val _ = translate ws_nums_def;
val _ = translate ws_sep_def;
val _ = translate ws_parse_def;
val _ = translate ws_show_def;
val line_cert = translate ws_line_def;

(* No translated function may keep a precondition: the loop below calls
   ws_line on every line a host can send. *)
val _ = if null (hyp line_cert) andalso
           not (can (find_term (can (match_term ``PRECONDITION x``))) (concl line_cert))
        then () else raise Fail "ws_line kept a precondition";

Quote add_cakeml:
  fun serve lax st is =
    case TextIO.inputLineWith #"\n" is of
      None => ()
    | Some ln =>
        (case ws_line lax st ln of
           (st1, out) => (TextIO.print out; serve lax st1 is))
End

val st0 = get_ml_prog_state ();
val WS_TYPE = fetch "-" "ws_init_v_thm" |> concl |> rator |> rator;

Theorem serve_spec:
  !lines st stv fs.
    BOOL lax laxv /\ ^WS_TYPE st stv ==>
    app (p:'ffi ffi_proj) ^(fetch_v "serve" st0) [laxv; stv; isv]
      (STDIO fs * INSTREAM_LINES #"\n" fd isv lines fs)
      (POSTv uv.
         &UNIT_TYPE () uv *
         STDIO (add_stdout (fastForwardFD fs fd) (concat (ws_outs lax st lines))) *
         INSTREAM_LINES #"\n" fd isv [] (fastForwardFD fs fd))
Proof
  Induct
  \\ rpt strip_tac
  \\ simp [Once STDIO_STD_streams] \\ xpull
  \\ simp [Once INSTREAM_LINES_fd_neq] \\ xpull
  \\ `CHAR #"\n" (Litv (Char #"\n"))` by simp [CHAR_def]
  >-
   (xcf "serve" st0
    \\ xlet `POSTv v. SEP_EXISTS k.
         STDIO (forwardFD fs fd k) *
         INSTREAM_LINES #"\n" fd isv [] (forwardFD fs fd k) *
         &OPTION_TYPE STRING_TYPE NONE v`
    >- (xapp_spec inputLineWith_spec_lines
        \\ qexistsl [`emp`, `[]`, `fs`, `fd`, `#"\n"`] \\ xsimpl)
    \\ gvs [OPTION_TYPE_def] \\ xmatch \\ xcon
    \\ simp [ws_outs_def, concat_def]
    \\ DEP_REWRITE_TAC [add_stdout_nil, STD_streams_fastForwardFD]
    \\ simp [] \\ xsimpl
    \\ rewrite_tac [Once STDIO_STD_streams] \\ xpull
    \\ xsimpl
    \\ simp [INSTREAM_LINES_fastForwardFD])
  \\ xcf "serve" st0
  \\ rename [`INSTREAM_LINES _ _ _ (line::lines) _`]
  \\ xlet `(POSTv v. SEP_EXISTS k.
         STDIO (forwardFD fs fd k) *
         INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k) *
         & (OPTION_TYPE STRING_TYPE (SOME line) v))`
  >- (xapp_spec inputLineWith_spec_lines
      \\ qexistsl [`emp`, `line::lines`, `fs`, `fd`, `#"\n"`] \\ xsimpl)
  \\ simp [Once INSTREAM_LINES_get_file_content] \\ xpull
  \\ gvs [OPTION_TYPE_def] \\ xmatch
  \\ xlet_auto >- xsimpl
  \\ Cases_on `ws_line lax st line` \\ gvs [PAIR_TYPE_def] \\ xmatch
  \\ `STD_streams (forwardFD fs fd k)` by simp [STD_streams_forwardFD]
  \\ xlet `POSTv uv. &UNIT_TYPE () uv * STDIO (add_stdout (forwardFD fs fd k) r) *
                     INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k)`
  >- (xapp \\ instantiate \\ xsimpl
      \\ qexistsl [`INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k)`,
                   `forwardFD fs fd k`] \\ xsimpl)
  \\ xapp
  \\ qexistsl [`emp`, `q`, `add_stdout (forwardFD fs fd k) r`]
  \\ xsimpl
  \\ conj_tac
  >- (DEP_REWRITE_TAC [INSTREAM_LINES_add_stdout] \\ simp [] \\ xsimpl)
  \\ DEP_REWRITE_TAC [GSYM add_stdout_fastForwardFD]
  \\ conj_tac >- simp []
  \\ DEP_REWRITE_TAC [INSTREAM_LINES_add_stdout]
  \\ conj_tac >- (DEP_REWRITE_TAC [STD_streams_fastForwardFD] \\ simp [])
  \\ DEP_REWRITE_TAC [fastForwardFD_forwardFD]
  \\ conj_tac >- simp []
  \\ `STD_streams (fastForwardFD fs fd)` by (simp [STD_streams_fastForwardFD])
  \\ drule STD_streams_stdout \\ strip_tac
  \\ drule_then assume_tac add_stdo_o \\ simp [concat_cons, ws_outs_def]
  \\ xsimpl
QED
