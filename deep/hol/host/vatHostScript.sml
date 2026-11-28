(*
  A vat whose turn is any translated HOL function.

  Given, from the CakeML translator, a declaration list P that binds

    turn : 's -> mlstring -> 's # mlstring list
    init : 's
    boot : mlstring list

  under the names tn, inn, bn, the program

    host_prog P tn inn bn = P ++ shim_decs ++ host_decs tn inn bn

  runs P, then the journaling shim of vatProg, then

    fun emits xs = case xs of [] => () | x::r => (#(emit) x nil; emits r)
    fun loop st = (input ();
                   case turn st (CopyAw8Str buf 0 64) of
                     (st2, outs) => (emits outs; loop st2))
    val () = (emits boot; loop init)

  host_prog_host_tree: the interaction tree of that program is
  host_tree turn init boot (vatHostTree): the journaling vat whose resident
  is the HOL function.  So it is a vat_tree, and vatNode's sequential
  machine on it is the function folded over the journal.
*)
Theory vatHost
Ancestors
  itree itreeResidual ast namespace namespaceProps semanticPrimitives
  itree_semantics itree_semanticsProps itree_semanticsEquiv ml_translator
  ml_prog
  vatProg vatShim vatNode vatNodeShim vatLoop vatHostProg vatHostTree
  vatHostBridge
Libs
  preamble

val _ = hide "turn";
val _ = hide "good";

Overload V[local] = “λx. Var (Short x)”
Overload N[local] = “λi. Lit (IntLit i)”
Overload Seq[local] = “λe1 e2. Let NONE e1 e2”
Overload Call[local] = “λf x. App Opapp [f; x]”

(* ---------- machine states ---------- *)

Definition emits_env_def:
  emits_env (envT:v sem_env) xsv =
    envT with v :=
      nsBind «xs» xsv
        (nsBind «emits» (Recclosure envT [(«emits»,«xs»,emits_body)] «emits»)
           envT.v)
End

(* emits is about to run its body on the list value xsv *)
Definition at_emits_def:
  at_emits envT xsv dst cs locs p dcs =
    Dstep dst (ExpVal (emits_env envT xsv) (Exp emits_body) cs locs p) dcs
End

Definition hloop_env_def:
  hloop_env tn (envL:v sem_env) stv =
    envL with v :=
      nsBind «st» stv
        (nsBind «loop» (Recclosure envL [(«loop»,«st»,hloop_body tn)] «loop»)
           envL.v)
End

(* the loop is about to run its body with state value stv *)
Definition at_hloop_def:
  at_hloop tn envL stv dst cs locs p dcs =
    Dstep dst (ExpVal (hloop_env tn envL stv) (Exp (hloop_body tn)) cs locs p)
      dcs
End

Definition envT_ok_def:
  envT_ok (envT:v sem_env) ln ⇔
    nsLookup envT.v (Short «nil») = SOME (Loc T ln) ∧
    nsLookup envT.c (Short «::») = SOME (2, TypeStamp «::» 1) ∧
    nsLookup envT.c (Short «[]») = SOME (0, TypeStamp «[]» 1)
End

Definition envL_ok_def:
  envL_ok (envL:v sem_env) envT tn turn_v lb ln ⇔
    envT_ok envT ln ∧
    nsLookup envL.v (Short «buf») = SOME (Loc T lb) ∧
    nsLookup envL.v (Short «emits») =
      SOME (Recclosure envT [(«emits»,«xs»,emits_body)] «emits») ∧
    nsLookup envL.v (Short tn) = SOME turn_v ∧
    tn ≠ «st» ∧ tn ≠ «loop» ∧
    ∃envI. nsLookup envL.v (Short «input») =
             SOME (Closure envI «u» input_body) ∧
           nsLookup envI.v (Short «buf») = SOME (Loc T lb) ∧
           nsLookup envI.v (Short «nil») = SOME (Loc T ln)
End

Definition hstore_ok_def:
  hstore_ok (dst:dstate) lb ln ⇔
    lb < LENGTH dst.refs ∧ ln < LENGTH dst.refs ∧ lb ≠ ln ∧
    (∃b. EL lb dst.refs = W8array b ∧ LENGTH b = 64) ∧
    EL ln dst.refs = W8array []
End

Theorem hstore_ok_append:
  hstore_ok dst lb ln ⇒ hstore_ok (dst with refs := dst.refs ++ r) lb ln
Proof
  rw[hstore_ok_def, EL_APPEND1]
QED

Theorem hstore_ok_lupdate:
  hstore_ok dst lb ln ∧ LENGTH r = 64 ⇒
  hstore_ok (dst with refs := LUPDATE (W8array r) lb dst.refs) lb ln
Proof
  rw[hstore_ok_def, EL_LUPDATE]
QED

(* ---------- stepping ---------- *)

Theorem later_after:
  returns benv X dst1 v1 cs1 locs p dcs ∧
  (∀env2. later benv G (Dstep dst1 (ExpVal env2 (Val v1) cs1 locs p) dcs)) ⇒
  later benv G X
Proof
  rw[returns_def, later_def] >> metis_tac[reach_trans]
QED

Theorem later_reach:
  reach benv X Y ∧ later benv G Y ⇒ later benv G X
Proof
  rw[later_def] >> metis_tac[reach_trans]
QED

(* X runs, asking the outside world nothing, to an emit of exactly `bytes`,
   and after that call returns it runs on to a state satisfying G *)
Definition emit_then_def:
  emit_then benv X bytes ln locs p dcs G ⇔
    ∃dstE envE csE.
      reach benv X (Dffi dstE (ExtCall «emit», bytes, [], ln, envE, csE)
                      locs p dcs) ∧
      later benv G
        (Dstep (dstE with refs := LUPDATE (W8array []) ln dstE.refs)
           (ExpVal envE (Val (Conv NONE [])) csE locs p) dcs)
End

Theorem emit_then_steps:
  emit_then benv (step_n benv k X) bytes ln locs p dcs G ⇒
  emit_then benv X bytes ln locs p dcs G
Proof
  rw[emit_then_def] >> metis_tac[reach_steps]
QED

Theorem emit_then_at_ffi:
  later benv G
    (Dstep (dstE with refs := LUPDATE (W8array []) ln dstE.refs)
       (ExpVal envE (Val (Conv NONE [])) csE locs p) dcs) ⇒
  emit_then benv
    (Dffi dstE (ExtCall «emit», bytes, [], ln, envE, csE) locs p dcs)
    bytes ln locs p dcs G
Proof
  rw[emit_then_def] >> metis_tac[reach_refl]
QED

Theorem emit_then_interp:
  emit_then benv X bytes ln locs p dcs G ⇒
  ∃k Z. interp benv X = Vis (ExtCall «emit», bytes, []) k ∧
        k (INR []) = interp benv Z ∧ G Z
Proof
  rw[emit_then_def, later_def] >>
  imp_res_tac reach_interp >> simp[interp_Dffi] >> metis_tac[]
QED

val hsteps = [
  step_n_pos, dstep_Exp, dstep_Val, estep_def, push_def, return_def,
  continue_def, application_def, getOpClass_def, do_app_def, do_opapp_def,
  store_lookup_def, store_alloc_def, EL_LUPDATE, EL_APPEND1, EL_APPEND2,
  do_con_check_def, build_conv_def, copy_array_def, ws_to_chars_def,
  find_recfun_simps, build_rec_env_def, nsLookup_nsBind, nsOptBind_def,
  pmatch_def, can_pmatch_all_def, pat_bindings_def, same_type_def,
  same_ctor_def, ctor_same_type_def, step_n_same, CONJUNCT1 step_n_def,
  TAKE_LENGTH_TOO_LONG];

(* take single steps with rule th until fin closes the goal *)
fun stepto 0 th (fin:tactic) : tactic = fin
  | stepto n th fin =
      fin ORELSE (irule th >> qexists_tac `1` >> simp hsteps >>
                  stepto (n - 1) th fin);

fun has pred (asl,g) = can (find_term pred) g;
val call_pat =
  ``itree_semantics$ExpVal env (Val vv) ((Capp Opapp [x] [], env')::cs) locs p``;
fun is_call t =
  let val (s,_) = match_term call_pat t in is_var (subst s ``vv:v``) end
  handle HOL_ERR _ => false;
val is_emits =
  can (match_term ``itree_semantics$ExpVal env (Exp emits_body) cs locs p``);
fun until_with ths stop th : tactic =
  REPEAT (fn gl => if has stop gl then NO_TAC gl
                   else (irule th >> qexists_tac `1` >> simp ths) gl);
val until = until_with hsteps;

(* ---------- emits ---------- *)

Theorem emits_nil:
  envT_ok envT ln ⇒
  returns benv
    (at_emits envT (Conv (SOME (TypeStamp «[]» 1)) []) dst cs locs p dcs)
    dst (Conv NONE []) cs locs p dcs
Proof
  rw[envT_ok_def, at_emits_def, emits_env_def, emits_body_def] >>
  stepto 12 returns_steps (MATCH_ACCEPT_TAC returns_now)
QED

Theorem emits_cons:
  envT_ok envT ln ∧ ln < LENGTH dst.refs ∧ EL ln dst.refs = W8array [] ⇒
  emit_then benv
    (at_emits envT (Conv (SOME (TypeStamp «::» 1)) [Litv (StrLit x); xsv])
       dst cs locs p dcs)
    (str_bytes x) ln locs p dcs ($= (at_emits envT xsv dst cs locs p dcs))
Proof
  rw[envT_ok_def, at_emits_def, emits_env_def, emits_body_def,
     str_bytes_def] >>
  stepto 20 emit_then_steps (irule emit_then_at_ffi) >>
  `LUPDATE (W8array []) ln dst.refs = dst.refs` by
    (irule lupdate_same >> simp[]) >>
  simp[] >>
  stepto 12 later_steps (irule later_now >> simp[] >> NO_TAC)
QED

(* emits returns unit to `loop sn`: the loop body is entered *)
Theorem enter_loop:
  ∀envX sn stv envL tn benv dst env2 cs locs p dcs.
    nsLookup envX.v (Short sn) = SOME stv ∧
    nsLookup envX.v (Short «loop») =
      SOME (Recclosure envL [(«loop»,«st»,hloop_body tn)] «loop») ⇒
    reach benv
      (Dstep dst (ExpVal env2 (Val (Conv NONE []))
                    ((Clet NONE (Call (V «loop») (V sn)), envX)::cs) locs p)
         dcs)
      (at_hloop tn envL stv dst cs locs p dcs)
Proof
  rw[at_hloop_def, hloop_env_def] >>
  stepto 12 reach_steps (MATCH_ACCEPT_TAC reach_refl)
QED

(* ---------- the invariant ---------- *)

(* Z is about to emit the messages xs and then loop in state st *)
Definition pending_def:
  pending ST tn turn_v lb ln locs p dcs st xs Z ⇔
    ∃envT xsv dst sn envX cs envL stv.
      Z = at_emits envT xsv dst
            ((Clet NONE (Call (V «loop») (V sn)), envX)::cs) locs p dcs ∧
      LIST_TYPE STRING_TYPE xs xsv ∧ hstore_ok dst lb ln ∧
      nsLookup envX.v (Short sn) = SOME stv ∧ ST st stv ∧
      nsLookup envX.v (Short «loop») =
        SOME (Recclosure envL [(«loop»,«st»,hloop_body tn)] «loop») ∧
      envL_ok envL envT tn turn_v lb ln
End

Theorem rec_str_alt:
  rec_str r = implode (MAP (λw. CHR (w2n w)) r)
Proof
  simp[rec_str_def, combinTheory.o_DEF]
QED

val rest_tm = rand (rhs (concl (SPEC_ALL hloop_body_def)));

(* one turn: from the top of the loop body, through the shim and the call
   of the turn function, to the emission of its messages *)
Theorem hloop_turn:
  (ST --> STRING_TYPE --> PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v ∧
  envL_ok envL envT tn turn_v lb ln ∧ hstore_ok dst lb ln ∧ ST st stv ⇒
  ∃envI cs1 b.
    shim_ready dst envI lb ln b ∧
    reach benv (at_hloop tn envL stv dst cs locs p dcs)
      (shim_start dst envI cs1 locs p dcs) ∧
    ∀r. LENGTH r = 64 ⇒
      later benv
        (pending ST tn turn_v lb ln locs p dcs
           (FST (turn st (rec_str r))) (SND (turn st (rec_str r))))
        (shim_done dst envI cs1 locs p dcs lb r)
Proof
  strip_tac >>
  qpat_assum `envL_ok _ _ _ _ _ _` (strip_assume_tac o SRULE [envL_ok_def]) >>
  qpat_assum `hstore_ok _ _ _` (strip_assume_tac o SRULE [hstore_ok_def]) >>
  qexistsl_tac [`envI with v := nsBind «u» (Conv NONE []) envI.v`,
                `(Clet NONE ^rest_tm, hloop_env tn envL stv)::cs`, `b`] >>
  rpt conj_tac
  >- simp[shim_ready_def]
  >- (simp[at_hloop_def, hloop_env_def, shim_start_def, hloop_body_def] >>
      stepto 12 reach_steps (MATCH_ACCEPT_TAC reach_refl)) >>
  rpt strip_tac >> simp[shim_done_def] >>
  qabbrev_tac `dst1 = dst with refs := LUPDATE (W8array r) lb dst.refs` >>
  `hstore_ok dst1 lb ln` by simp[Abbr `dst1`, hstore_ok_lupdate] >>
  drule_all arrow_returns >>
  disch_then (qspec_then `dst1.refs` strip_assume_tac) >>
  qmatch_asmsub_rename_tac `(STRING_TYPE --> _) _ gv` >>
  `EL lb dst1.refs = W8array r ∧ lb < LENGTH dst1.refs` by
    simp[Abbr `dst1`, EL_LUPDATE] >>
  simp[hloop_env_def, rec_str_alt] >>
  (* the call turn st ... : first the partial application *)
  until is_call later_steps >>
  first_x_assum (qspecl_then [`benv`,`dst1`] (assume_tac o SRULE [])) >>
  irule later_after >> first_assum (irule_at (Pos last)) >> gen_tac >>
  `STRING_TYPE (rec_str r) (Litv (StrLit (rec_str r)))` by
    simp[STRING_TYPE_def] >>
  qpat_x_assum `(STRING_TYPE --> _) _ gv` assume_tac >>
  drule_all arrow_returns >>
  disch_then (qspec_then `dst1.refs ++ refs'` strip_assume_tac) >>
  Cases_on `turn st (rec_str r)` >> gvs[PAIR_TYPE_def] >>
  qmatch_asmsub_rename_tac `LIST_TYPE STRING_TYPE outs outsv` >>
  qmatch_asmsub_rename_tac `ST st2 stv2` >>
  (* then the application to the record *)
  first_x_assum (qspecl_then [`benv`,`dst1 with refs := dst1.refs ++ refs'`]
     (assume_tac o SRULE [rec_str_alt])) >>
  irule later_after >> first_assum (irule_at (Pos last)) >> gen_tac >>
  (* the pair is taken apart and emits is entered *)
  until is_emits later_steps >>
  irule later_now >> REWRITE_TAC[pending_def] >>
  qexistsl_tac [`envT`,`outsv`,
                `dst1 with refs := dst1.refs ++ refs' ++ refs''`,`«st2»`] >>
  simp[at_emits_def, emits_env_def, envL_ok_def, hloop_env_def] >>
  gvs[GSYM rec_str_alt] >> gvs[hstore_ok_def, EL_APPEND1]
QED

(* ---------- the loop is the vat of the function ---------- *)

Theorem pending_host_tree:
  (ST --> STRING_TYPE --> PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v ∧
  pending ST tn turn_v lb ln locs p dcs st xs Z ⇒
  host_tree turn st xs (interp benv Z)
Proof
  strip_tac >> irule host_tree_coind >>
  qexists_tac `λf st xs t.
    f = turn ∧
    ∃Z. t = interp benv Z ∧ pending ST tn turn_v lb ln locs p dcs st xs Z` >>
  reverse conj_tac >- (simp[] >> metis_tac[]) >>
  pop_assum kall_tac >> simp[] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `pending _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [pending_def]) >>
  qpat_assum `envL_ok _ _ _ _ _ _` (strip_assume_tac o SRULE [envL_ok_def]) >>
  qpat_assum `hstore_ok _ _ _` (strip_assume_tac o SRULE [hstore_ok_def]) >>
  Cases_on `a2` >> gvs[LIST_TYPE_def, STRING_TYPE_def]
  >- ( (* nothing pending: return to the loop, which asks for an input *)
    drule emits_nil >>
    disch_then (qspecl_then [`p`,`locs`,`dst`,`dcs`,
       `(Clet NONE (Call (V «loop») (V sn)),envX)::cs`,`benv`]
       (strip_assume_tac o SRULE [returns_def])) >>
    qspecl_then [`envX`,`sn`,`stv`,`envL`,`tn`,`benv`,`dst`,`env2`,`cs`,
                 `locs`,`p`,`dcs`] mp_tac enter_loop >>
    simp[] >> strip_tac >>
    drule_all hloop_turn >>
    disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] strip_assume_tac) >>
    imp_res_tac reach_interp >> gvs[] >>
    drule shim_tree >>
    disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs1`,`benv`] strip_assume_tac) >>
    `LENGTH b' = 64` by gvs[shim_ready_def] >>
    gvs[] >> conj_tac
    >- (rpt strip_tac >>
        qpat_x_assum `∀r. LENGTH r = 64 ⇒ later _ _ _`
          (qspec_then `1w::q` mp_tac) >>
        simp[later_def] >> strip_tac >>
        imp_res_tac reach_interp >> metis_tac[]) >>
    rpt strip_tac >>
    qpat_x_assum `∀r. LENGTH r = 64 ∧ HD r ≠ 1w ⇒ _`
      (qspec_then `r0` mp_tac) >>
    simp[] >> strip_tac >> simp[] >>
    first_x_assum (qspec_then `x::q` mp_tac) >> simp[] >> strip_tac >> simp[])
  >- ( (* a message pending: emit it *)
    drule emits_cons >>
    disch_then (qspecl_then [`v2_2`,`h`,`p`,`locs`,`dst`,`dcs`,
       `(Clet NONE (Call (V «loop») (V sn)),envX)::cs`,`benv`] mp_tac) >>
    simp[] >> strip_tac >>
    drule emit_then_interp >> strip_tac >> gvs[] >>
    qexists_tac `at_emits envT v2_2 dst
       ((Clet NONE (Call (V «loop») (V sn)),envX)::cs) locs p dcs` >>
    simp[pending_def] >> metis_tac[])
QED

(* ---------- the whole program ---------- *)

Definition host_env_ok_def:
  host_env_ok (E:v sem_env) tn inn bn turn_v init_v boot_v ⇔
    nsLookup E.v (Short tn) = SOME turn_v ∧
    nsLookup E.v (Short inn) = SOME init_v ∧
    nsLookup E.v (Short bn) = SOME boot_v ∧
    nsLookup E.c (Short «::») = SOME (2, TypeStamp «::» 1) ∧
    nsLookup E.c (Short «[]») = SOME (0, TypeStamp «[]» 1)
End

val dsteps = [dstep_def, dcontinue_def, dpush_def, dreturn_def,
  smallStepPropsTheory.collapse_env_def, extend_dec_env_def,
  host_env_ok_def, input_body_def, emits_body_def, hloop_body_def,
  astTheory.pat_bindings_def, pmatch_def, do_con_check_def];

val is_emits_open =
  can (match_term
    ``itree_semantics$ExpVal env (Exp (Mat (Var (Short «xs»)) pes)) cs locs p``);
fun env_of pat tm =
  hd (snd (strip_comb (find_term (can (match_term pat)) tm)));
(* the witnesses of `pending` are read off the state that was reached *)
fun pending_witnesses (asl,g) =
  let
    val envT = env_of ``Recclosure e [(«emits»,x,b)] «emits»`` g
    val envL = env_of ``Recclosure e [(«loop»,x,b)] «loop»`` g
    val st = find_term (can (match_term ``itree_semantics$Dstep a b c``)) g
    val (dstT, dcsT) =
      case snd (strip_comb st) of [a,_,c] => (a,c) | _ => fail()
    val fr = find_term (can (match_term
               ``(itree_semantics$Clet NONE e, envx:v sem_env)``)) g
    val envX = snd (pairSyntax.dest_pair fr)
  in
    MAP_EVERY EXISTS_TAC
      [``LENGTH (dst:dstate).refs``, ``LENGTH (dst:dstate).refs + 1``,
       ``unknown_loc``, ``Pcon NONE []``, dcsT, envT, ``boot_v:v``, dstT,
       ``inn:mlstring``, envX, ``[]:ctxt list``, envL, ``init_v:v``] (asl,g)
  end;

(* the shim's and the host's declarations run to the first emission *)
Theorem host_decs_enter:
  host_env_ok (envc +++ genv +++ start_env) tn inn bn turn_v init_v boot_v ∧
  ¬MEM tn host_names ∧ ¬MEM inn host_names ∧ ¬MEM bn host_names ∧
  ST init init_v ∧ LIST_TYPE STRING_TYPE boot boot_v ⇒
  later start_env
    (λZ. ∃lb ln locs p dcs.
           pending ST tn turn_v lb ln locs p dcs init boot Z)
    (Dstep dst (Env envc)
       [CdlocalG empty_dec_env genv (shim_decs ++ host_decs tn inn bn)])
Proof
  rw[host_names_def, shim_decs_def, host_decs_def] >>
  gvs[host_env_ok_def, extend_dec_env_def] >>
  until_with (hsteps @ dsteps) is_emits_open later_steps >>
  irule later_now >> BETA_TAC >> PURE_REWRITE_TAC [pending_def] >>
  pending_witnesses >>
  simp[at_emits_def, emits_env_def, envL_ok_def, envT_ok_def, hstore_ok_def,
       emits_body_def, hloop_body_def, input_body_def, EL_APPEND1, EL_APPEND2]
QED

(* The program is the vat of the function. *)
Theorem host_prog_host_tree:
  Decls init_env (init_state (ffi:'ffi ffi_state)) P envP sP ∧
  prog_syntax_ok P ∧ sP.ffi = ffi ∧
  host_env_ok (envP +++ start_env) tn inn bn turn_v init_v boot_v ∧
  ¬MEM tn host_names ∧ ¬MEM inn host_names ∧ ¬MEM bn host_names ∧
  (ST --> STRING_TYPE --> PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v ∧
  ST init init_v ∧ LIST_TYPE STRING_TYPE boot boot_v ⇒
  host_tree turn init boot (itree_semantics (host_prog P tn inn bn))
Proof
  strip_tac >>
  drule_all decls_prefix >>
  disch_then (qspec_then `shim_decs ++ host_decs tn inn bn`
    strip_assume_tac) >>
  gvs[] >>
  drule_all host_decs_enter >>
  disch_then (qspec_then `dst` (strip_assume_tac o SRULE [later_def])) >>
  drule_all pending_host_tree >>
  disch_then (qspec_then `start_env` mp_tac) >>
  imp_res_tac reach_interp >> imp_res_tac interp_n >>
  gvs[itree_semantics_def, host_prog_def]
QED

(* the environment of the hypothesis, in the form ml_progLib computes with *)
Theorem extend_start_env:
  envP +++ start_env = merge_env envP init_env
Proof
  `init_env = start_env` by
    (qspec_then `ARB:unit ffi_state` mp_tac itree_semanticsEquivTheory.start_env >>
     simp[init_state_env_thm]) >>
  simp[merge_env_def, extend_dec_env_def, sem_env_component_equality]
QED

(* H1: it follows the journaling discipline, so vatNode's crash refinement,
   and everything else stated for vat_tree, applies to it. *)
Theorem host_prog_vat_tree:
  Decls init_env (init_state (ffi:'ffi ffi_state)) P envP sP ∧
  prog_syntax_ok P ∧ sP.ffi = ffi ∧
  host_env_ok (envP +++ start_env) tn inn bn turn_v init_v boot_v ∧
  ¬MEM tn host_names ∧ ¬MEM inn host_names ∧ ¬MEM bn host_names ∧
  (ST --> STRING_TYPE --> PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v ∧
  ST init init_v ∧ LIST_TYPE STRING_TYPE boot boot_v ⇒
  vat_tree (itree_semantics (host_prog P tn inn bn))
Proof
  strip_tac >> drule_all host_prog_host_tree >> metis_tac[host_tree_vat_tree]
QED

(* H2: the sequential machine M on the program is the function folded over
   the journal: every output of M is a prefix of the fold, and the whole
   fold is an output of M. *)
Theorem host_prog_mrun:
  Decls init_env (init_state (ffi:'ffi ffi_state)) P envP sP ∧
  prog_syntax_ok P ∧ sP.ffi = ffi ∧
  host_env_ok (envP +++ start_env) tn inn bn turn_v init_v boot_v ∧
  ¬MEM tn host_names ∧ ¬MEM inn host_names ∧ ¬MEM bn host_names ∧
  (ST --> STRING_TYPE --> PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v ∧
  ST init init_v ∧ LIST_TYPE STRING_TYPE boot boot_v ⇒
  (∀J g t'.
     mrun (itree_semantics (host_prog P tn inn bn)) J g t' ∧
     EVERY rec_ok J ⇒
     g ≼ MAP str_bytes boot ++ run_outs turn init J) ∧
  (∀J. EVERY rec_ok J ⇒
       ∃t'. mrun (itree_semantics (host_prog P tn inn bn)) J
              (MAP str_bytes boot ++ run_outs turn init J) t' ∧
            host_tree turn (run_state turn init J) [] t')
Proof
  strip_tac >> drule_all host_prog_host_tree >> strip_tac >>
  metis_tac[host_tree_mrun_prefix, host_tree_mrun_complete]
QED

Theorem host_tree_m_output:
  host_tree turn init boot (t0:'r vtree) ∧ m_output t0 J g ∧ EVERY rec_ok J ⇒
  ∃n. n ≤ LENGTH J ∧ g ≼ MAP str_bytes boot ++ run_outs turn init (TAKE n J)
Proof
  rw[m_output_def] >> qexists_tac `n` >> simp[] >>
  irule host_tree_mrun_prefix >> first_assum (irule_at Any) >>
  simp[EVERY_TAKE]
QED

(* Whatever the node did, with however many crashes, the output of each of
   its incarnations is a prefix of the function folded over a prefix of the
   final journal.  With host_prog_host_tree this is about the program. *)
Theorem host_tree_crash_refinement:
  host_tree turn init boot (t0:'r vtree) ∧ (nstep t0)꙳ (node_init t0) s ⇒
  EVERY rec_ok s.journal ∧
  EVERY (λg. ∃n. n ≤ LENGTH s.journal ∧
                 g ≼ MAP str_bytes boot ++
                     run_outs turn init (TAKE n s.journal))
        (s.seg :: s.past)
Proof
  strip_tac >> drule host_tree_vat_tree >> strip_tac >>
  drule_all crash_refinement >> strip_tac >> simp[] >>
  conj_tac >- metis_tac[host_tree_m_output] >>
  fs[EVERY_MEM] >> rw[] >> irule host_tree_m_output >>
  simp[EVERY_MEM] >> metis_tac[]
QED
