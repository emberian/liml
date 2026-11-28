(*
  The board program run on concrete records, inside the logic, before it is
  compiled: CakeML's small-step semantics is evaluated on board_prog, each
  jget is answered with the next record, and the bytes handed to emit are
  read off.  The two theorems say what a panel and a source emit on the
  records of the demonstration scenario, as runs of the sequential machine
  `mrun` of vatNode (the machine each vat is in the system model vatSys).
  If the program did anything else, this theory would not build.  The
  *_turn theorems say the same runs are what the pure function board_turn
  (boardTurn) computes: agreement of the program with its specification on
  these records, by evaluation, not yet for all records.
*)
Theory boardRun
Ancestors
  itree itreeResidual ast namespace semanticPrimitives itree_semantics
  itree_semanticsProps vatProg vatShim vatNode vatLoop boardProg boardTurn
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

Theorem mrun_at_emit:
  step_n benv k X = Dffi st (ExtCall «emit», out, [], n, env', cs) locs p dcs ⇒
  mrun (interp benv
          (Dstep (st with refs := LUPDATE (W8array []) n st.refs)
             (ExpVal env' (Val (Conv NONE [])) cs locs p) dcs)) J g t' ⇒
  mrun (interp benv X) J (out::g) t'
Proof
  rpt strip_tac >>
  `interp benv X =
   interp benv (Dffi st (ExtCall «emit», out, [], n, env', cs) locs p dcs)` by
    metis_tac[interp_step_n] >>
  simp[interp_Dffi] >> simp[Once mrun_cases]
QED

Theorem mrun_at_jget:
  step_n benv k X = Dffi st (ExtCall «jget», c, b, n, env', cs) locs p dcs ⇒
  LENGTH b = LENGTH r ⇒
  mrun (interp benv
          (Dstep (st with refs := LUPDATE (W8array r) n st.refs)
             (ExpVal env' (Val (Conv NONE [])) cs locs p) dcs)) J g t' ⇒
  mrun (interp benv X) (r::J) g t'
Proof
  rpt strip_tac >>
  `interp benv X =
   interp benv (Dffi st (ExtCall «jget», c, b, n, env', cs) locs p dcs)` by
    metis_tac[interp_step_n] >>
  simp[interp_Dffi] >> simp[Once mrun_cases]
QED

(* ---------- evaluation ---------- *)

(* check_type is defined with an existential, which EVAL leaves as
   ∃w. a = w; give it that instance *)
Theorem exists_eq_eval:
  $? ($= (a:'a)) = T
Proof
  `$= a = (λw. a = w)` by simp[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> simp[]
QED

val init_tm = “Dstep start_dstate (Decl (Dlocal [] board_prog)) []”;

(* run from X to the next FFI call: EVAL, and wherever it stops at an
   existential from check_type, rewrite that and go on *)
fun to_ffi X =
  let fun at_ffi th = same_const (fst (strip_comb (rhs (concl th)))) “Dffi”
      fun go n th =
        if at_ffi th then th
        else if n = 0 then
          (print_term (rhs (concl th)); failwith "did not reach an FFI call")
        else go (n - 1)
               (CONV_RULE (RHS_CONV (REWRITE_CONV [exists_eq_eval] THENC EVAL)) th)
  in go 8 (EVAL “step_n start_env 6000 ^X”) end;

fun parts th =
  let val (st, ev, locs, p, dcs) =
        case snd (strip_comb (rhs (concl th))) of
          [a,b,c,d,e] => (a,b,c,d,e) | _ => fail()
      val (name, conf, bytes, n, env, cs) =
        case pairSyntax.strip_pair ev of
          [a,b,c,d,e,f] => (a,b,c,d,e,f) | _ => fail()
  in (st, name, conf, bytes, n, env, cs, locs, p, dcs) end;

fun after th reply =
  let val (st, _, _, _, n, env, cs, locs, p, dcs) = parts th
  in “Dstep (^st with refs := LUPDATE (W8array ^reply) ^n (^st).refs)
        (ExpVal ^env (Val (Conv NONE [])) ^cs ^locs ^p) ^dcs” end;

fun is_call s th = aconv (#2 (parts th)) “ExtCall ^(stringSyntax.fromMLstring s |> (fn t => “implode ^t”) |> EVAL |> concl |> rhs)”;

(* answer jget with each record in turn; after each, expect two emits *)
fun run recs =
  let
    fun turn (X, acc) r =
      let val j = to_ffi X
          val _ = aconv (#2 (parts j)) “ExtCall «jget»” orelse failwith "expected jget"
          val e1 = to_ffi (after j r)
          val _ = aconv (#2 (parts e1)) “ExtCall «emit»” orelse failwith "expected emit"
          val e2 = to_ffi (after e1 “[]:word8 list”)
          val _ = aconv (#2 (parts e2)) “ExtCall «emit»” orelse failwith "expected second emit"
          val _ = print ("emit " ^ term_to_string (#3 (parts e1)) ^ "\n")
          val _ = print ("emit " ^ term_to_string (#3 (parts e2)) ^ "\n")
      in (after e2 “[]:word8 list”, (j, r, e1, e2) :: acc) end
    val (last, acc) = List.foldl (fn (r, s) => turn s r) (init_tm, []) recs
    val base = ISPEC “interp start_env ^last” (cj 1 mrun_rules)
    fun back ((j, r, e1, e2), th) =
      let val th2 = MATCH_MP (MATCH_MP mrun_at_emit e2) th
          val th1 = MATCH_MP (MATCH_MP mrun_at_emit e1) th2
          val jm = SPEC_ALL (MATCH_MP mrun_at_jget j)
          val rv = rand (rand (fst (dest_imp (concl jm))))
          val jm = INST [rv |-> r] jm
          val len = EQT_ELIM (EVAL (fst (dest_imp (concl jm))))
      in MATCH_MP (MP jm len) th1 end
  in List.foldl back base acc end;

fun lits tm = rhs (concl (EVAL tm));
fun recs_of tm = fst (listSyntax.dest_list (lits tm));

fun finish th : tactic =
  REWRITE_TAC [itree_semantics_def] >>
  CONV_TAC (QUANT_CONV (RATOR_CONV (RAND_CONV EVAL) THENC
                        RATOR_CONV (RATOR_CONV (RAND_CONV EVAL)))) >>
  EXISTS_TAC (rand (concl th)) >> ACCEPT_TAC th;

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

val panel_thm = run (recs_of “panel_recs”);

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
  finish panel_thm
QED

(* the CakeML program emits what the pure turn function says *)
Theorem panel_run_turn:
  ∃t. mrun (itree_semantics board_prog) panel_recs
        (board_run board_s0 panel_recs) t
Proof
  finish panel_thm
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

val source_thm = run (recs_of “source_recs”);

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
  finish source_thm
QED

Theorem source_run_turn:
  ∃t. mrun (itree_semantics board_prog) source_recs
        (board_run board_s0 source_recs) t
Proof
  finish source_thm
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

val a_thm = run (recs_of “story_a”);
val b_thm = run (recs_of “story_b”);
val a2_thm = run (recs_of “story_a ++ [refresh_rec]”);
val b2_thm = run (recs_of “story_b ++ [refresh_rec]”);

fun by_run th : tactic =
  REWRITE_TAC [itree_semantics_def] >>
  CONV_TAC (RATOR_CONV (RAND_CONV EVAL) THENC
            RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))) >>
  ACCEPT_TAC th;

(* After A and after B the panel has emitted two messages per record, and
   the messages to the screen are the same three patches; the same REFRESH
   then makes the panel poke rail in A and harbor in B.  So everything this
   interface ever drew does not determine what its next click does: a save
   must hold more than the picture (here, the bound route). *)
Theorem same_pixels_different_click:
  ∃ga gb ta tb ta' tb'.
    mrun (itree_semantics board_prog) story_a ga ta ∧
    mrun (itree_semantics board_prog) story_b gb tb ∧
    LENGTH ga = 2 * LENGTH story_a ∧ LENGTH gb = 2 * LENGTH story_b ∧
    to_screen ga = to_screen gb ∧
    to_screen ga = [bmsg 254w [8w; 1w; 0w; 0w; 0w; 1w];
                    bmsg 254w [8w; 1w; 1w; 7w; 1w; 1w];
                    bmsg 254w [8w; 2w; 0w; 0w; 0w; 2w]] ∧
    mrun (itree_semantics board_prog) (story_a ++ [refresh_rec])
      (ga ++ [bmsg 2w [4w; 2w]; bnull]) ta' ∧
    mrun (itree_semantics board_prog) (story_b ++ [refresh_rec])
      (gb ++ [bmsg 1w [4w; 2w]; bnull]) tb' ∧
    bmsg 2w [4w; 2w] ≠ bmsg 1w [4w; 2w]
Proof
  map_every (fn th => EXISTS_TAC (rand (rator (concl th)))) [a_thm, b_thm] >>
  map_every (fn th => EXISTS_TAC (rand (concl th)))
    [a_thm, b_thm, a2_thm, b2_thm] >>
  rpt conj_tac
  >- by_run a_thm
  >- by_run b_thm
  >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC
  >- by_run a2_thm
  >- by_run b2_thm
  >- EVAL_TAC
QED
