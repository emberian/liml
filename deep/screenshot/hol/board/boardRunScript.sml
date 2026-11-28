(*
  The board on the records of the demonstration scenario.

  board_prog emits, on any journal, board_turn folded over it
  (boardProg.board_prog_run, from the host construction).  Here that fold is
  evaluated on concrete records: what a panel and a source emit in the
  scenario, and two histories of the panel that have drawn the same picture
  and answer the next click differently.
*)
Theory boardRun
Ancestors
  itree_semantics vatNode boardTurn boardProg
Libs
  preamble

(* the record of message (u,i) with payload pl (vatSys rec_of u i (d::pl)) *)
Definition brec_def:
  brec (u:word8) (i:num) (pl:word8 list) =
    1w :: u :: n2w i :: n2w (i DIV 256) :: TAKE 60 (pl ++ REPLICATE 60 0w)
End

(* a 61-byte message to vat d with payload pl *)
Definition bmsg_def:
  bmsg (d:word8) (pl:word8 list) = d :: TAKE 60 (pl ++ REPLICATE 60 0w)
End

Definition bnull_def:
  bnull = bmsg 0w []
End

(* a run of the program on records J: the fold, by evaluation *)
fun run_tac lemma : tactic =
  REWRITE_TAC [GSYM lemma] >> match_mp_tac board_prog_run >> EVAL_TAC;

(* ---------- the panel (vat 3) ---------- *)

Definition panel_recs_def:
  panel_recs =
    [brec 255w 0 [1w; 2w];           (* CONFIG: you are a panel *)
     brec 255w 1 [6w; 1w];           (* CLICK harbor *)
     brec 1w 0 [5w; 1w; 1w; 7w];     (* harbor: DATA(epoch 1, rev 1, 7) *)
     brec 255w 2 [6w; 2w];           (* CLICK rail *)
     brec 255w 3 [6w; 2w];           (* CLICK rail *)
     brec 1w 1 [5w; 1w; 2w; 9w];     (* late harbor bulletin, epoch 1 *)
     brec 2w 0 [5w; 2w; 1w; 5w];     (* rail's reply to the first SUB, epoch 2 *)
     brec 2w 1 [5w; 3w; 1w; 5w];     (* rail's reply to the second, epoch 3 *)
     brec 2w 2 [5w; 3w; 1w; 5w];     (* the same revision again *)
     brec 255w 4 [7w]]               (* REFRESH *)
End

Theorem panel_outs:
  board_run board_s0 panel_recs =
        [bnull; bnull;
         bmsg 1w [3w; 1w]; bmsg 254w [8w; 1w; 0w; 0w; 0w; 1w];
         bnull; bmsg 254w [8w; 1w; 1w; 7w; 1w; 1w];
         bmsg 2w [3w; 2w]; bmsg 254w [8w; 2w; 0w; 0w; 0w; 2w];
         bmsg 2w [3w; 3w]; bmsg 254w [8w; 3w; 0w; 0w; 0w; 3w];
         bnull; bnull;                 (* refused: not the bound route *)
         bnull; bnull;                 (* refused: stale epoch *)
         bnull; bmsg 254w [8w; 3w; 2w; 5w; 1w; 3w];
         bnull; bnull;                 (* refused: cursor not newer *)
         bmsg 2w [4w; 3w]; bnull]
Proof
  EVAL_TAC
QED

Theorem panel_run:
  ∃t. mrun (itree_semantics board_prog) panel_recs
        [bnull; bnull;
         bmsg 1w [3w; 1w]; bmsg 254w [8w; 1w; 0w; 0w; 0w; 1w];
         bnull; bmsg 254w [8w; 1w; 1w; 7w; 1w; 1w];
         bmsg 2w [3w; 2w]; bmsg 254w [8w; 2w; 0w; 0w; 0w; 2w];
         bmsg 2w [3w; 3w]; bmsg 254w [8w; 3w; 0w; 0w; 0w; 3w];
         bnull; bnull;                 (* refused: not the bound route *)
         bnull; bnull;                 (* refused: stale epoch *)
         bnull; bmsg 254w [8w; 3w; 2w; 5w; 1w; 3w];
         bnull; bnull;                 (* refused: cursor not newer *)
         bmsg 2w [4w; 3w]; bnull] t
Proof
  run_tac panel_outs
QED

(* ---------- a source (rail, vat 2) ---------- *)

Definition source_recs_def:
  source_recs =
    [brec 255w 0 [1w; 1w; 5w];       (* CONFIG: you are a source, value 5 *)
     brec 255w 1 [2w; 6w];           (* PUB 6, nobody subscribed *)
     brec 3w 0 [3w; 2w];             (* SUB(epoch 2) from vat 3 *)
     brec 3w 1 [3w; 1w];             (* SUB(epoch 1), an older one arriving late *)
     brec 3w 2 [4w; 2w];             (* POKE(epoch 2) from vat 3 *)
     brec 3w 3 [4w; 1w];             (* POKE with a stale epoch *)
     brec 4w 0 [4w; 2w];             (* POKE from a vat that is not the subscriber *)
     brec 255w 2 [2w; 8w];           (* PUB 8 *)
     brec 255w 3 [9w];               (* an unknown tag *)
     brec 255w 4 [1w; 2w];           (* a second CONFIG: ignored *)
     brec 3w 4 [3w; 3w]]             (* SUB(epoch 3): newer, adopted *)
End

Theorem source_outs:
  board_run board_s0 source_recs =
        [bnull; bnull;
         bmsg 0w [5w; 0w; 2w; 6w]; bnull;
         bmsg 3w [5w; 2w; 2w; 6w]; bnull;
         bnull; bnull;                 (* refused: not newer *)
         bmsg 3w [5w; 2w; 3w; 6w]; bnull;
         bnull; bnull;                 (* refused: stale epoch *)
         bnull; bnull;                 (* refused: not the subscriber *)
         bmsg 3w [5w; 2w; 4w; 8w]; bnull;
         bnull; bnull;
         bnull; bnull;
         bmsg 3w [5w; 3w; 4w; 8w]; bnull]
Proof
  EVAL_TAC
QED

Theorem source_run:
  ∃t. mrun (itree_semantics board_prog) source_recs
        [bnull; bnull;
         bmsg 0w [5w; 0w; 2w; 6w]; bnull;
         bmsg 3w [5w; 2w; 2w; 6w]; bnull;
         bnull; bnull;                 (* refused: not newer *)
         bmsg 3w [5w; 2w; 3w; 6w]; bnull;
         bnull; bnull;                 (* refused: stale epoch *)
         bnull; bnull;                 (* refused: not the subscriber *)
         bmsg 3w [5w; 2w; 4w; 8w]; bnull;
         bnull; bnull;
         bnull; bnull;
         bmsg 3w [5w; 3w; 4w; 8w]; bnull] t
Proof
  run_tac source_outs
QED

(* ---------- the picture does not determine the next click ---------- *)

(* Two histories of the panel.  In both the user clicks harbor and harbor's
   reading is shown; then in A the user clicks rail, in B clicks harbor
   again.  The reply to the second click is still on its way. *)
Definition story_a_def:
  story_a =
    [brec 255w 0 [1w; 2w];           (* CONFIG: you are a panel *)
     brec 255w 1 [6w; 1w];           (* CLICK harbor *)
     brec 1w 0 [5w; 1w; 1w; 7w];     (* harbor: DATA(epoch 1, rev 1, 7) *)
     brec 255w 2 [6w; 2w]]           (* CLICK rail *)
End

Definition story_b_def:
  story_b =
    [brec 255w 0 [1w; 2w];
     brec 255w 1 [6w; 1w];
     brec 1w 0 [5w; 1w; 1w; 7w];
     brec 255w 2 [6w; 1w]]           (* CLICK harbor *)
End

Definition refresh_rec_def:
  refresh_rec = brec 255w 3 [7w]
End

(* the messages addressed to the screen: everything ever shown *)
Definition to_screen_def:
  to_screen (g:word8 list list) =
    FILTER (λm. case m of [] => F | d::_ => d = 254w) g
End

Theorem after_a[local]:
  board_run board_s0 story_a ++ [bmsg 2w [4w; 2w]; bnull] =
  board_run board_s0 (story_a ++ [refresh_rec])
Proof
  EVAL_TAC
QED

Theorem after_b[local]:
  board_run board_s0 story_b ++ [bmsg 1w [4w; 2w]; bnull] =
  board_run board_s0 (story_b ++ [refresh_rec])
Proof
  EVAL_TAC
QED

(* After A and after B the program has emitted ga and gb (two messages per
   record), and the messages to the screen in ga and in gb are the same
   three patches; the same REFRESH then makes the panel poke rail after A
   and harbor after B.  So everything this interface ever drew does not
   determine what its next click does: a save must hold more than the
   picture (here, the bound route). *)
Theorem same_pixels_different_click:
  ∃ga gb.
    (∃t. mrun (itree_semantics board_prog) story_a ga t) ∧
    (∃t. mrun (itree_semantics board_prog) story_b gb t) ∧
    LENGTH ga = 2 * LENGTH story_a ∧ LENGTH gb = 2 * LENGTH story_b ∧
    to_screen ga = to_screen gb ∧
    to_screen ga = [bmsg 254w [8w; 1w; 0w; 0w; 0w; 1w];
                    bmsg 254w [8w; 1w; 1w; 7w; 1w; 1w];
                    bmsg 254w [8w; 2w; 0w; 0w; 0w; 2w]] ∧
    (∃t. mrun (itree_semantics board_prog) (story_a ++ [refresh_rec])
           (ga ++ [bmsg 2w [4w; 2w]; bnull]) t) ∧
    (∃t. mrun (itree_semantics board_prog) (story_b ++ [refresh_rec])
           (gb ++ [bmsg 1w [4w; 2w]; bnull]) t) ∧
    bmsg 2w [4w; 2w] ≠ bmsg 1w [4w; 2w]
Proof
  qexistsl_tac [`board_run board_s0 story_a`, `board_run board_s0 story_b`] >>
  rpt conj_tac
  >- (match_mp_tac board_prog_run >> EVAL_TAC)
  >- (match_mp_tac board_prog_run >> EVAL_TAC)
  >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC
  >- (REWRITE_TAC [after_a] >> match_mp_tac board_prog_run >> EVAL_TAC)
  >- (REWRITE_TAC [after_b] >> match_mp_tac board_prog_run >> EVAL_TAC)
  >- EVAL_TAC
QED
