(*
  The whole vat program follows the journaling discipline:
  vat_tree (itree_semantics vat_prog).

  The resident's state is a CakeML closure built up by the inputs so far.
  `good v` says a closure value is a total pure function on bytes: applied
  to a byte, in any store and under any continuation, it returns a byte in
  finitely many steps without touching the store or the outside world.
*)
Theory vatLoop
Ancestors
  itree itreeResidual ast namespace namespaceProps semanticPrimitives
  itree_semantics itree_semanticsProps vatProg vatShim vatNode vatNodeShim
Libs
  preamble

Definition reach_def:
  reach benv X Y ⇔ ∃k. step_n benv k X = Y
End

Theorem reach_refl:
  reach benv X X
Proof
  simp[reach_def] >> qexists_tac `0` >> simp[step_n_def]
QED

Theorem reach_trans:
  reach benv X Y ∧ reach benv Y Z ⇒ reach benv X Z
Proof
  rw[reach_def] >> qexists_tac `k' + k` >> simp[step_n_add]
QED

Theorem reach_interp:
  reach benv X Y ⇒ interp benv X = interp benv Y
Proof
  rw[reach_def] >> simp[interp_step_n]
QED

Theorem reach_n:
  step_n benv k X = Y ⇒ reach benv X Y
Proof
  metis_tac[reach_def]
QED

(* X reaches the point of returning value v to continuation cs *)
Definition returns_def:
  returns benv X dst v cs locs p dcs ⇔
    ∃env2. reach benv X (Dstep dst (ExpVal env2 (Val v) cs locs p) dcs)
End

Theorem returns_steps:
  returns benv (step_n benv k X) dst v cs locs p dcs ⇒
  returns benv X dst v cs locs p dcs
Proof
  rw[returns_def, reach_def] >> qexistsl_tac [`env2`,`k' + k`] >>
  simp[step_n_add]
QED

Theorem returns_after:
  returns benv X dst1 v1 cs1 locs p dcs ∧
  (∀env2. returns benv (Dstep dst1 (ExpVal env2 (Val v1) cs1 locs p) dcs)
            dst v cs locs p dcs) ⇒
  returns benv X dst v cs locs p dcs
Proof
  rw[returns_def] >> metis_tac[reach_trans]
QED

Theorem returns_now:
  returns benv (Dstep dst (ExpVal env2 (Val v) cs locs p) dcs)
    dst v cs locs p dcs
Proof
  metis_tac[returns_def, reach_refl]
QED

Definition good_def:
  good v ⇔
    ∀w. ∃w'. ∀benv dst env0 env1 cs locs p dcs.
      returns benv
        (Dstep dst (ExpVal env0 (Val v)
                      ((Capp Opapp [Litv (Word8 w)] [], env1)::cs) locs p) dcs)
        dst (Litv (Word8 w')) cs locs p dcs
End

Theorem dst_with_refs[simp]:
  (dst with refs := dst.refs) = (dst:dstate)
Proof
  simp[dstate_component_equality]
QED

Theorem find_recfun_simps:
  find_recfun n [] = NONE ∧
  find_recfun n ((f,x,e)::funs) =
    if f = n then SOME (x,e) else find_recfun n funs
Proof
  rw[] >> simp[Once find_recfun_def]
QED

val step_defs = [
  step_n_pos, dstep_Exp, dstep_Val, estep_def, push_def, return_def,
  continue_def, application_def, getOpClass_def, do_app_def, do_opapp_def,
  store_lookup_def, store_assign_def, store_v_same_type_def, EL_LUPDATE,
  do_eq_def, lit_same_type_def, do_if_def, nsOptBind_def, do_con_check_def,
  build_conv_def, copy_array_def, ws_to_chars_def, lupdate_twice,
  step_n_same, do_arith_def, check_type_def, the_Litv_Word8_def,
  the_Litv_IntLit_def, do_conversion_def, find_recfun_simps, build_rec_env_def,
  nsLookup_nsBind, step_n_def];

val steps = CONJUNCT1 step_n_def :: List.take (step_defs, length step_defs - 1);

Theorem reach_steps:
  reach benv (step_n benv k X) Z ⇒ reach benv X Z
Proof
  rw[reach_def] >> qexists_tac `k' + k` >> simp[step_n_add]
QED

fun run n = irule returns_steps >> qexists_tac n >> simp steps;
val call = irule returns_after >> first_assum (irule_at (Pos last)) >> gen_tac;
fun fin n = irule returns_steps >> qexists_tac n >> simp step_defs >>
            simp[returns_now];
fun use_good q =
  qpat_x_assum q (strip_assume_tac o SRULE [SKOLEM_THM] o SRULE [good_def]);

Theorem good_id:
  good (Closure env «x» (Var (Short «x»)))
Proof
  rw[good_def] >> qexists_tac `w` >> rpt gen_tac >> fin `2`
QED

Theorem good_add:
  good st ∧ nsLookup envC.v (Short «st») = SOME st ∧
  nsLookup envC.v (Short «arg») = SOME (Litv (Word8 a)) ⇒
  good (Closure envC «x» (App (Arith Add (WordT W8))
          [App Opapp [Var (Short «st»); Var (Short «x»)]; Var (Short «arg»)]))
Proof
  strip_tac >> use_good `good st` >> simp[good_def] >> gen_tac >>
  qexists_tac `f w + a` >> rpt gen_tac >> run `8` >> call >> fin `1`
QED

Theorem good_xor:
  good st ∧ nsLookup envC.v (Short «st») = SOME st ∧
  nsLookup envC.v (Short «arg») = SOME (Litv (Word8 a)) ⇒
  good (Closure envC «x» (App (Arith Xor (WordT W8))
          [App Opapp [Var (Short «st»); Var (Short «x»)]; Var (Short «arg»)]))
Proof
  strip_tac >> use_good `good st` >> simp[good_def] >> gen_tac >>
  qexists_tac `word_xor (f w) a` >> rpt gen_tac >> run `8` >> call >> fin `1`
QED

Theorem good_twice:
  good st ∧ nsLookup envC.v (Short «st») = SOME st ⇒
  good (Closure envC «x»
          (App Opapp [Var (Short «st»);
                      App Opapp [Var (Short «st»); Var (Short «x»)]]))
Proof
  strip_tac >> use_good `good st` >> simp[good_def] >> gen_tac >>
  qexists_tac `f (f w)` >> rpt gen_tac >> run `6` >> call >>
  run `2` >> call >> simp[returns_now]
QED

(* ---------- one turn of the event loop ---------- *)

Definition base_ok_def:
  base_ok (envR:v sem_env) lb ln lo ⇔
    nsLookup envR.v (Short «buf») = SOME (Loc T lb) ∧
    nsLookup envR.v (Short «nil») = SOME (Loc T ln) ∧
    nsLookup envR.v (Short «out») = SOME (Loc T lo) ∧
    (∃envI. nsLookup envR.v (Short «input») =
              SOME (Closure envI «u» input_body) ∧
            nsLookup envI.v (Short «buf») = SOME (Loc T lb) ∧
            nsLookup envI.v (Short «nil») = SOME (Loc T ln)) ∧
    (∃envS. nsLookup envR.v (Short «show») =
              SOME (Closure envS «st» (Fun «n» show_body)) ∧
            nsLookup envS.v (Short «out») = SOME (Loc T lo) ∧
            nsLookup envS.v (Short «nil») = SOME (Loc T ln))
End

Definition store_ok_def:
  store_ok (dst:dstate) lb ln lo ⇔
    lb < LENGTH dst.refs ∧ ln < LENGTH dst.refs ∧ lo < LENGTH dst.refs ∧
    lb ≠ ln ∧ lb ≠ lo ∧ ln ≠ lo ∧
    (∃b. EL lb dst.refs = W8array b ∧ LENGTH b = 64) ∧
    EL ln dst.refs = W8array [] ∧
    (∃ob. EL lo dst.refs = W8array ob ∧ LENGTH ob = 8)
End

Definition loop_env_def:
  loop_env (envR:v sem_env) stv n =
    envR with v :=
      nsBind «n» (Litv (IntLit n))
        (nsBind «st» stv
           (nsBind «loop»
              (Recclosure envR [(«loop»,«st»,Fun «n» loop_body)] «loop»)
              envR.v))
End

(* the loop is about to run its body: resident state stv, turn number n *)
Definition at_loop_def:
  at_loop envR stv n dst cs locs p dcs =
    Dstep dst (ExpVal (loop_env envR stv n) (Exp loop_body) cs locs p) dcs
End

Definition later_def:
  later benv G Z ⇔ ∃W. reach benv Z W ∧ G W
End

Theorem later_steps:
  later benv G (step_n benv k Z) ⇒ later benv G Z
Proof
  rw[later_def] >> metis_tac[reach_steps, reach_trans, reach_n]
QED

Theorem later_now:
  G Z ⇒ later benv G Z
Proof
  metis_tac[later_def, reach_refl]
QED

(* X runs, without asking the outside world anything, to one emit call, and
   after that call returns it runs on to a state satisfying G *)
Definition turn_def:
  turn benv X ln locs p dcs G ⇔
    ∃dstE bytes envE csE.
      reach benv X (Dffi dstE (ExtCall «emit», bytes, [], ln, envE, csE)
                      locs p dcs) ∧
      later benv G
        (Dstep (dstE with refs := LUPDATE (W8array []) ln dstE.refs)
           (ExpVal envE (Val (Conv NONE [])) csE locs p) dcs)
End

Theorem turn_steps:
  turn benv (step_n benv k X) ln locs p dcs G ⇒ turn benv X ln locs p dcs G
Proof
  rw[turn_def] >> metis_tac[reach_steps]
QED

Theorem turn_after:
  returns benv X dst1 v1 cs1 locs p dcs ∧
  (∀env2. turn benv (Dstep dst1 (ExpVal env2 (Val v1) cs1 locs p) dcs)
            ln locs p dcs G) ⇒
  turn benv X ln locs p dcs G
Proof
  rw[returns_def, turn_def] >> metis_tac[reach_trans]
QED

Theorem turn_at_ffi:
  later benv G
    (Dstep (dstE with refs := LUPDATE (W8array []) ln dstE.refs)
       (ExpVal envE (Val (Conv NONE [])) csE locs p) dcs) ⇒
  turn benv (Dffi dstE (ExtCall «emit», bytes, [], ln, envE, csE) locs p dcs)
    ln locs p dcs G
Proof
  rw[turn_def] >> metis_tac[reach_refl]
QED

val call_pat =
  ``itree_semantics$ExpVal env (Val vv) ((Capp Opapp [x] [], env')::cs) locs p``;
fun has p (asl,g) = can (find_term p) g;
fun is_call t =
  let val (s,_) = match_term call_pat t in is_var (subst s ``vv:v``) end
  handle HOL_ERR _ => false;
fun is_loop t =
  (can (match_term ``itree_semantics$ExpVal env (Exp loop_body) cs locs p``) t);
fun is_ffi t = (can (match_term
  ``itree_semantics$Dffi a b c d e``) t);
fun until stop th : tactic =
  REPEAT (fn gl => if has stop gl then NO_TAC gl
                   else (irule th >> qexists_tac `1` >>
                         simp (show_body_def :: steps)) gl);
val tcall = irule turn_after >> first_assum (irule_at (Pos last)) >> gen_tac;

val rest2_tm = rand (rhs (concl loop_body_def));
val tail_tm = rand (rand (rand rest2_tm));

Overload turn_goal =
  ``λenvR n cs locs p dcs lb ln lo W.
      ∃st2 dst2. W = at_loop envR st2 (n + 1) dst2 cs locs p dcs ∧
                 good st2 ∧ store_ok dst2 lb ln lo``;

(* from the resident's new state st2 to the next iteration *)
Theorem turn_probe:
  good st2 ∧ store_ok dst lb ln lo ∧
  nsLookup envA.v (Short «n») = SOME (Litv (IntLit n)) ∧
  nsLookup envA.v (Short «loop») =
    SOME (Recclosure envR [(«loop»,«st»,Fun «n» loop_body)] «loop») ∧
  nsLookup envA.v (Short «show») =
    SOME (Closure envS «st» (Fun «n» show_body)) ∧
  nsLookup envS.v (Short «out») = SOME (Loc T lo) ∧
  nsLookup envS.v (Short «nil») = SOME (Loc T ln) ⇒
  turn benv
    (Dstep dst (ExpVal e0 (Val st2)
                  ((Clet (SOME «st2») ^tail_tm, envA)::cs) locs p) dcs)
    ln locs p dcs (turn_goal envR n cs locs p dcs lb ln lo)
Proof
  strip_tac >> gvs[store_ok_def] >>
  qpat_assum `good st2`
    (strip_assume_tac o SRULE [SKOLEM_THM] o SRULE [good_def]) >>
  until is_call turn_steps >> tcall >>
  until is_call turn_steps >> tcall >>
  until is_call turn_steps >> tcall >>
  until is_call turn_steps >> tcall >>
  until is_ffi turn_steps >>
  irule turn_at_ffi >>
  until is_loop later_steps >>
  irule later_now >>
  simp[at_loop_def, loop_env_def, store_ok_def, EL_LUPDATE] >>
  qexists_tac `st2` >> simp[]
QED

(* one whole turn: from the top of the loop body, through the shim, to the
   top of the loop body again *)
Theorem loop_turn:
  base_ok envR lb ln lo ∧ store_ok dst lb ln lo ∧ good stv ⇒
  ∃envI cs1 b.
    shim_ready dst envI lb ln b ∧
    reach benv (at_loop envR stv n dst cs locs p dcs)
      (shim_start dst envI cs1 locs p dcs) ∧
    ∀r. LENGTH r = 64 ⇒
      turn benv (shim_done dst envI cs1 locs p dcs lb r) ln locs p dcs
        (turn_goal envR n cs locs p dcs lb ln lo)
Proof
  strip_tac >> gvs[base_ok_def] >>
  qpat_assum `store_ok _ _ _ _` (strip_assume_tac o SRULE [store_ok_def]) >>
  qexistsl_tac [`envI with v := nsBind «u» (Conv NONE []) envI.v`,
                `(Clet NONE ^rest2_tm, loop_env envR stv n)::cs`, `b`] >>
  rpt conj_tac
  >- simp[shim_ready_def, nsLookup_nsBind]
  >- (irule reach_n >> qexists_tac `6` >>
      simp (at_loop_def :: loop_env_def :: shim_start_def :: loop_body_def ::
            step_defs)) >>
  rpt strip_tac >> simp[shim_done_def] >>
  `store_ok (dst with refs := LUPDATE (W8array r) lb dst.refs) lb ln lo` by
    simp[store_ok_def, EL_LUPDATE] >>
  Cases_on `EL 1 r = 43w`
  >- (irule turn_steps >> qexists_tac `24` >> simp (loop_env_def :: steps) >>
      irule turn_probe >> simp[nsLookup_nsBind] >>
      irule_at Any good_add >> simp[nsLookup_nsBind] >> metis_tac[]) >>
  Cases_on `EL 1 r = 94w`
  >- (irule turn_steps >> qexists_tac `31` >> simp (loop_env_def :: steps) >>
      irule turn_probe >> simp[nsLookup_nsBind] >>
      irule_at Any good_xor >> simp[nsLookup_nsBind] >> metis_tac[]) >>
  Cases_on `EL 1 r = 64w`
  >- (irule turn_steps >> qexists_tac `38` >> simp (loop_env_def :: steps) >>
      irule turn_probe >> simp[nsLookup_nsBind] >>
      irule_at Any good_twice >> simp[nsLookup_nsBind] >> metis_tac[]) >>
  irule turn_steps >> qexists_tac `38` >> simp (loop_env_def :: steps) >>
  irule turn_probe >> simp[nsLookup_nsBind] >> metis_tac[]
QED

Theorem interp_Dffi:
  interp benv (Dffi st (s,ws1,ws2,n,env',cs) locs p dcs) =
    Vis (s,ws1,ws2)
      (λa. case a of
           | INL x => Ret (FinalFFI (s,ws1,ws2) x)
           | INR y =>
               if LENGTH ws2 = LENGTH y then
                 interp benv
                   (Dstep (st with refs := LUPDATE (W8array y) n st.refs)
                      (ExpVal env' (Val (Conv NONE [])) cs locs p) dcs)
               else Ret (FinalFFI (s,ws1,ws2) FFI_failed))
Proof
  simp[Once interp, step_until_halt_Dffi]
QED

val loop_turn' = Q.GENL [`benv`,`cs`,`dcs`,`dst`,`envR`,`lb`,`ln`,`lo`,
                         `locs`,`n`,`p`,`stv`] loop_turn;

(* The event loop, entered with any good resident state, follows the
   journaling discipline for ever. *)
Theorem loop_vat_tree:
  base_ok envR lb ln lo ∧ store_ok dst lb ln lo ∧ good stv ⇒
  vat_tree (interp benv (at_loop envR stv n dst cs locs p dcs))
Proof
  strip_tac >>
  irule vat_tree_coind >>
  qexists_tac `λt.
    (∃envR stv n dst cs.
       base_ok envR lb ln lo ∧ store_ok dst lb ln lo ∧ good stv ∧
       t = interp benv (at_loop envR stv n dst cs locs p dcs)) ∨
    (∃X envR n cs.
       t = interp benv X ∧ base_ok envR lb ln lo ∧
       turn benv X ln locs p dcs (turn_goal envR n cs locs p dcs lb ln lo))` >>
  conj_tac >- (simp[] >> disj1_tac >> metis_tac[]) >>
  simp[] >> rpt strip_tac
  >- ( (* at the top of the loop *)
    qspecl_then [`benv`,`cs`,`dcs`,`dst'`,`envR'`,`lb`,`ln`,`lo`,
                 `locs`,`n`,`p`,`stv'`] mp_tac loop_turn' >>
    simp[] >> strip_tac >>
    drule reach_interp >> strip_tac >>
    drule shim_tree >>
    disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs1`,`benv`] strip_assume_tac) >>
    `LENGTH b = 64` by gvs[shim_ready_def] >>
    gvs[] >> conj_tac
    >- (rpt strip_tac >> disj2_tac >>
        qexistsl_tac [`shim_done dst' envI cs1 locs p dcs lb (1w::q)`,
                      `envR'`,`n`,`cs`] >> simp[]) >>
    rpt strip_tac >>
    first_x_assum (qspec_then `r0` mp_tac) >> simp[] >> strip_tac >> simp[] >>
    first_x_assum (qspec_then `x::q` mp_tac) >> simp[])
  >- ( (* in a turn, before its emit *)
    qpat_x_assum `turn _ _ _ _ _ _ _`
      (strip_assume_tac o SRULE [turn_def, later_def]) >>
    imp_res_tac reach_interp >> gvs[] >>
    simp[interp_Dffi] >> disj1_tac >>
    qexistsl_tac [`envR'`,`st2`,`n + 1`,`dst2`,`cs`] >> simp[])
QED

Theorem loop_vat_tree_gen:
  X = at_loop envR stv n dst cs locs p dcs ∧
  nsLookup envR.v (Short «buf») = SOME (Loc T lb) ∧
  nsLookup envR.v (Short «nil») = SOME (Loc T ln) ∧
  nsLookup envR.v (Short «out») = SOME (Loc T lo) ∧
  nsLookup envR.v (Short «input») = SOME (Closure envI «u» input_body) ∧
  nsLookup envI.v (Short «buf») = SOME (Loc T lb) ∧
  nsLookup envI.v (Short «nil») = SOME (Loc T ln) ∧
  nsLookup envR.v (Short «show») =
    SOME (Closure envS «st» (Fun «n» show_body)) ∧
  nsLookup envS.v (Short «out») = SOME (Loc T lo) ∧
  nsLookup envS.v (Short «nil») = SOME (Loc T ln) ∧
  store_ok dst lb ln lo ∧ good stv ⇒
  vat_tree (interp benv X)
Proof
  rw[] >> irule loop_vat_tree >> simp[base_ok_def] >> metis_tac[]
QED

(* ---------- the whole program ---------- *)

(* The declarations of vat_prog run, by evaluation of CakeML's small-step
   function, to the first entry of the event loop. *)
val init_tm = ``Dstep start_dstate (Decl (Dlocal [] vat_prog)) []``;
val prog_enters_loop =
  EVAL ``step_n start_env 48 ^init_tm``;
val state_tm = rhs (concl prog_enters_loop);
val (dst_tm, ev_tm, dcs_tm) =
  case snd (strip_comb state_tm) of [a,b,c] => (a,b,c) | _ => fail();
val (cs_tm, locs_tm, p_tm) =
  case snd (strip_comb ev_tm) of [_,_,c,l,p] => (c,l,p) | _ => fail();
fun env_of pat = hd (snd (strip_comb (find_term (can (match_term pat)) state_tm)));
val envR_tm = env_of ``Recclosure e f «loop»``;
val envI_tm = env_of ``Closure e «u» b``;
val envS_tm = env_of ``Closure e «st» b``;
val stv_tm = find_term (can (match_term ``Closure e «x» b``)) state_tm;

val entry_thm =
  REWRITE_RULE [prog_enters_loop]
    (INST [``benv:v sem_env`` |-> ``start_env``, ``k:num`` |-> ``48:num``,
           ``X:dstep_result`` |-> init_tm] interp_step_n);

Theorem vat_prog_vat_tree:
  vat_tree (itree_semantics vat_prog)
Proof
  REWRITE_TAC [itree_semantics_def, GSYM entry_thm] >>
  MATCH_MP_TAC
    (INST [``X:dstep_result`` |-> state_tm, ``benv:v sem_env`` |-> ``start_env``,
           ``envR:v sem_env`` |-> envR_tm, ``envI:v sem_env`` |-> envI_tm,
           ``envS:v sem_env`` |-> envS_tm, ``stv:v`` |-> stv_tm,
           ``n:int`` |-> ``0:int``, ``dst:dstate`` |-> dst_tm,
           ``cs:ctxt list`` |-> cs_tm, ``locs:locs`` |-> locs_tm,
           ``p:pat`` |-> p_tm, ``dcs:decl_ctxt`` |-> dcs_tm,
           ``lb:num`` |-> ``0:num``, ``ln:num`` |-> ``1:num``,
           ``lo:num`` |-> ``2:num``] loop_vat_tree_gen) >>
  rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC)
  >- (simp[store_ok_def] >> EVAL_TAC)
  >- simp[good_id]
QED

(* The single-node crash refinement, for the program that runs. *)
Theorem vat_prog_crash_refinement:
  (nstep (itree_semantics vat_prog))^* (node_init (itree_semantics vat_prog)) s ⇒
  EVERY rec_ok s.journal ∧
  m_output (itree_semantics vat_prog) s.journal s.seg ∧
  EVERY (m_output (itree_semantics vat_prog) s.journal) s.past
Proof
  strip_tac >> irule crash_refinement >> simp[vat_prog_vat_tree]
QED
