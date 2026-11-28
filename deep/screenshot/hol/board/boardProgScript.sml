(*
  The board: the one CakeML program that every vat of the demonstration
  interface runs (harbor, rail, panel).

    board_prog = host_prog board_decs «board_turn_str» «board_init» «board_boot»
               = board_decs ++ shim_decs ++ host_decs ...

  board_decs is what the CakeML translator produced from the pure function
  board_turn (boardTurn, boardTrans); shim_decs is the journaling input
  shim of vatProg; host_decs is the generic event loop of deep/hol/host.
  There is no hand-written CakeML here.

  By the host construction's theorem the program's interaction tree is the
  journaling vat of the function, so, for every list of records:
    board_prog_vat_tree            it follows the journaling discipline
    board_prog_run, _run_prefix    what the sequential machine emits on a
                                   journal J is board_run board_s0 J: the
                                   turn function folded over J
    board_prog_crash_refinement    whatever the crashing node did, each
                                   incarnation's output is a prefix of that
                                   fold on a prefix of the final journal

  Records and messages (vatSys): a vat consuming a message reads the
  64-byte record
      r[1] sender   r[4] tag   r[5..7] arguments a1 a2 a3
  and every emit is a 61-byte message: destination vat, tag, arguments.

  State (seven bytes, all zero at start):
      s0 role      0 unconfigured, 1 source, 2 panel
    source:  s1 value   s2 revision   s3 subscriber (0 none)
             s4 the subscriber's epoch
    panel:   s1 bound provider   s2 epoch   s3 cursor (last accepted
             revision)   s4 headline value   s5 click count
             s6 headline provider

  Tags and what a turn does (every other case: no change, two null emits):
    1 CONFIG(role,v0)  only while unconfigured, role 1 or 2:
                       s0 := role; a source also value := v0, revision := 1
    2 PUB(v)       source: value := v, revision + 1;
                   emit1 = to subscriber: DATA(epoch, revision', v)
    3 SUB(e)       source, only if it has no subscriber or e > the epoch it
                   holds: subscriber := sender, epoch := e;
                   emit1 = to sender: DATA(e, revision, value)
    4 POKE(e)      source, only if sender = subscriber and e = the epoch
                   held: revision + 1;
                   emit1 = to sender: DATA(e, revision', value)
    5 DATA(e,rev,v) panel, admitted iff sender = bound provider and
                   e = epoch and rev > cursor:
                   cursor := rev, headline := v, headline provider := sender;
                   emit2 = to 254: PATCH(clicks, sender, v, rev, epoch)
    6 CLICK(p)     panel: provider := p, epoch + 1, cursor := 0,
                   headline := 0, headline provider := 0, clicks + 1;
                   emit1 = to p: SUB(epoch');
                   emit2 = to 254: PATCH(clicks', 0, 0, 0, epoch')
    7 REFRESH      panel: emit1 = to bound provider: POKE(epoch)
    8 PATCH(clicks, provider, value, rev, epoch)   panel to the screen (254)

  Exactly two emits of 61 bytes per turn; a null emit is 61 zero bytes
  (addressed to vat 0).  Epochs, revisions and click counts are bytes,
  compared as numbers 0..255 with no wrap-around rule: after a panel's
  255th click its epoch wraps to 0 and sources refuse its subscriptions; a
  revision that wraps is refused by the cursor.
*)
Theory boardProg
Ancestors
  mlstring ml_translator ml_prog std_prelude itree_semantics
  vatProg vatNode vatHostProg vatHostTree vatHost boardTurn boardTrans
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "boardTrans";

(* everything the translator declared, std_prelude included *)
Definition board_decs_def:
  board_decs = ^(vatHostLib.current_prog ())
End

Definition board_prog_def:
  board_prog = host_prog board_decs «board_turn_str» «board_init» «board_boot»
End

val hosted = vatHostLib.host_prog_thms
  { tn = “«board_turn_str»”, inn = “«board_init»”, bn = “«board_boot»”,
    turn_cert = board_turn_str_cert, init_cert = board_init_cert,
    boot_cert = board_boot_cert, prog_def = SOME board_decs_def };

Theorem board_prog_host_tree =
  REWRITE_RULE [GSYM board_prog_def] (#host_tree hosted)

Theorem board_prog_vat_tree =
  REWRITE_RULE [GSYM board_prog_def] (#vat_tree hosted)

Theorem board_prog_mrun =
  REWRITE_RULE [GSYM board_prog_def] (#mrun hosted)

(* ---------- from strings back to bytes ---------- *)

Theorem bytes_of_rec_str[local]:
  bytes_of_str (rec_str r) = r
Proof
  simp[bytes_of_str_def, rec_str_def, MAP_MAP_o, combinTheory.o_DEF,
       ORD_CHR, w2n_lt_256]
QED

Theorem str_bytes_of_bytes[local]:
  str_bytes (str_of_bytes m) = m
Proof
  simp[str_bytes_def, str_of_bytes_def, MAP_MAP_o, combinTheory.o_DEF,
       ORD_CHR, w2n_lt_256]
QED

(* the host's fold of the string function is the fold of board_turn *)
Theorem board_run_outs:
  ∀J s. run_outs board_turn_str s J = board_run s J
Proof
  Induct >> simp[run_outs_def, board_run_def] >> rpt gen_tac >>
  simp[board_turn_str_def, bytes_of_rec_str] >>
  pairarg_tac >> gvs[MAP_MAP_o, combinTheory.o_DEF, str_bytes_of_bytes]
QED

(* ---------- the program is the fold of board_turn ---------- *)

(* on any journal the machine reaches the whole fold ... *)
Theorem board_prog_run:
  EVERY rec_ok J ⇒
  ∃t'. mrun (itree_semantics board_prog) J (board_run board_s0 J) t'
Proof
  strip_tac >>
  qspec_then `J` mp_tac (CONJUNCT2 board_prog_mrun) >>
  simp[board_run_outs, board_boot_def, board_init_def] >> metis_tac[]
QED

(* ... and emits nothing else *)
Theorem board_prog_run_prefix:
  mrun (itree_semantics board_prog) J g t' ∧ EVERY rec_ok J ⇒
  g ≼ board_run board_s0 J
Proof
  strip_tac >>
  drule_all (CONJUNCT1 board_prog_mrun) >>
  simp[board_run_outs, board_boot_def, board_init_def]
QED

(* The node of vatNode (durable journal, crash and restart at any step)
   running board_prog: every incarnation's output is a prefix of board_turn
   folded over a prefix of the final journal. *)
Theorem board_prog_crash_refinement:
  (nstep (itree_semantics board_prog))꙳
     (node_init (itree_semantics board_prog)) s ⇒
  EVERY rec_ok s.journal ∧
  EVERY (λg. ∃n. n ≤ LENGTH s.journal ∧
                 g ≼ board_run board_s0 (TAKE n s.journal))
        (s.seg :: s.past)
Proof
  strip_tac >>
  mp_tac (MATCH_MP (GEN_ALL host_tree_crash_refinement
                    |> SRULE [GSYM AND_IMP_INTRO] |> SPEC_ALL)
            board_prog_host_tree |> GEN_ALL) >>
  disch_then drule >>
  simp[board_run_outs, board_boot_def, board_init_def]
QED
