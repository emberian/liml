(*
  From big-step certificates to steps of the interaction-tree semantics.

  The CakeML translator certifies a function by a clocked functional
  big-step evaluation in a fixed empty state (ml_translatorTheory Arrow),
  and a list of declarations by evaluate_dec_list (ml_progTheory Decls).
  The vat theorems are about step_n of itree_semantics, inside an arbitrary
  surrounding program.  This theory connects the two, using upstream's
  big-step/small-step equivalence and the relation between smallStep and
  the itree semantics:

    arrow_returns   applying a certified function value to a certified
                    argument, in any store and under any continuation,
                    returns a certified result after finitely many steps,
                    with the store only extended and no FFI call.
    decls_prefix    a certified declaration list P at the front of a
                    program P ++ rest runs to the point where rest is about
                    to run in the environment P produced.
*)
Theory vatHostBridge
Ancestors
  itree namespace ast ffi semanticPrimitives semanticPrimitivesProps
  evaluate evaluateProps bigStep bigClock funBigStepEquiv bigSmallEquiv
  smallStep smallStepProps itree_semantics itree_semanticsProps
  itree_semanticsEquiv evaluate_dec ml_prog ml_translator
  vatShim vatNode vatLoop
Libs
  preamble

val _ = hide "turn";
val _ = hide "good";

(* ---------- the two context datatypes ---------- *)

Theorem ctxt_frame_rel_total[local]:
  ∀c. ∃sc. ctxt_frame_rel c sc
Proof
  Cases >> simp[ctxt_frame_rel_cases]
QED

Theorem ctxt_rel_total:
  ∀cs. ∃scs. ctxt_rel cs scs
Proof
  Induct >> simp[ctxt_rel_def] >> PairCases >> gvs[ctxt_rel_def] >>
  qspec_then `h0` strip_assume_tac ctxt_frame_rel_total >>
  qexistsl_tac [`(sc,h1)`,`scs`] >> simp[]
QED

Theorem ctxt_frame_rel_inj[local]:
  ctxt_frame_rel a c ∧ ctxt_frame_rel b c ⇒ a = b
Proof
  rw[ctxt_frame_rel_cases] >> gvs[]
QED

Theorem ctxt_rel_inj:
  ∀a b c. ctxt_rel a c ∧ ctxt_rel b c ⇒ a = b
Proof
  simp[ctxt_rel_def] >> Induct >> rw[] >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  metis_tac[ctxt_frame_rel_inj]
QED

(* ---------- smallStep runs are itree-semantics runs ---------- *)

Theorem cml_to_itree:
  ∀benv st dev' dcs st2 dev2' dcs2 dst dev.
    (decl_step_reln benv)꙳ (st, dev', dcs) (st2, dev2', dcs2) ∧
    st2.ffi = st.ffi ∧ dstate_rel dst st ∧ deval_rel dev dev' ⇒
    ∃n dst2 dev2.
      step_n benv n (Dstep dst dev dcs) = Dstep dst2 dev2 dcs2 ∧
      dstate_rel dst2 st2 ∧ deval_rel dev2 dev2'
Proof
  rw[decl_step_reln_eq_step_n_cml] >>
  qspecl_then [`n`,`dst`,`dev`,`dcs`,`(st,dev',dcs)`,`benv`] mp_tac
    dstep_result_rel_n' >>
  impl_tac >- simp[dget_ffi_def, dstep_result_rel_cases] >>
  simp[Once dstep_result_rel_cases] >> strip_tac >>
  qexists_tac `n` >> simp[]
QED

(* a smallStep state for a dstate; the FFI state is the translator's *)
Definition cml_state_def:
  cml_state (dst:dstate) =
    empty_state with <| refs := dst.refs;
                        next_type_stamp := dst.next_type_stamp;
                        next_exn_stamp := dst.next_exn_stamp;
                        eval_state := dst.eval_state |>
End

Theorem dstate_rel_cml_state:
  dstate_rel dst (cml_state dst)
Proof
  simp[dstate_rel_def, cml_state_def]
QED

(* ---------- a certified function, called from anywhere ---------- *)

Theorem eval_rel_returns:
  eval_rel (empty_state with refs := dst.refs) env exp
           (empty_state with refs := dst.refs ++ refs') u ⇒
  returns benv (Dstep dst (ExpVal env (Exp exp) cs locs p) dcs)
    (dst with refs := dst.refs ++ refs') u cs locs p dcs
Proof
  rw[eval_rel_def] >>
  qmatch_asmsub_abbrev_tac `evaluate s1 env [exp] = (s2,_)` >>
  `s1.eval_state = NONE` by simp[Abbr `s1`, empty_state_def] >>
  `evaluate T env s1 exp (s2, Rval u)` by
    simp[functional_evaluate, list_result_def] >>
  drule big_clocked_to_unclocked >> simp[] >> strip_tac >>
  drule (iffRL small_big_exp_equiv) >>
  simp[small_eval_def, to_small_st_def, Abbr `s1`, Abbr `s2`] >>
  strip_tac >>
  qspec_then `cs` strip_assume_tac ctxt_rel_total >>
  drule e_step_add_ctxt >> disch_then (qspec_then `scs` mp_tac) >>
  simp[] >> strip_tac >>
  drule e_step_reln_decl_step_reln >>
  disch_then (qspecl_then [`benv`,`cml_state dst`,`locs`,`p`,`dcs`] mp_tac) >>
  simp[] >> strip_tac >>
  qspecl_then [`benv`,
      `cml_state dst with <|refs := dst.refs; ffi := empty_state.ffi|>`,
      `ExpVal env (Exp exp) scs locs p`, `dcs`,
      `cml_state dst with <|refs := dst.refs ++ refs';
                            ffi := empty_state.ffi|>`,
      `ExpVal env' (Val u) scs locs p`, `dcs`, `dst`,
      `ExpVal env (Exp exp) cs locs p`] mp_tac cml_to_itree >>
  impl_tac >- simp[dstate_rel_def, cml_state_def, deval_rel_cases] >>
  simp[deval_rel_cases, PULL_EXISTS] >> rpt strip_tac >>
  `cs' = cs` by metis_tac[ctxt_rel_inj] >>
  `dst2 = dst with refs := dst.refs ++ refs'` by
     gvs[dstate_rel_def, cml_state_def, dstate_component_equality] >>
  simp[returns_def, reach_def] >> qexistsl_tac [`env'`,`n`] >> gvs[]
QED

Theorem arrow_returns:
  (A --> B) f fv ∧ A x xv ⇒
  ∀refs. ∃refs' u.
    B (f x) u ∧
    ∀benv dst env0 env1 cs locs p dcs.
      dst.refs = refs ⇒
      returns benv
        (Dstep dst (ExpVal env0 (Val fv) ((Capp Opapp [xv] [], env1)::cs)
                      locs p) dcs)
        (dst with refs := refs ++ refs') u cs locs p dcs
Proof
  rw[Arrow_def, AppReturns_def] >>
  first_x_assum drule >>
  disch_then (qspec_then `refs` strip_assume_tac) >>
  qexistsl_tac [`refs'`,`u`] >> rw[] >>
  drule eval_rel_returns >>
  disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] assume_tac) >>
  irule returns_steps >> qexists_tac `1` >>
  simp[step_n_pos, dstep_Val, estep_def, continue_def, application_def,
       getOpClass_def, step_n_def]
QED

(* ---------- a certified declaration list at the front of a program ------ *)

Theorem small_eval_decs_prefix:
  ∀env (st:'ffi state) decs st' new_env envc lenv genv enva rest.
    small_eval_decs env st decs (st', Rval new_env) ∧
    env = envc +++ genv +++ lenv +++ enva ⇒
    ∃envc' genv'.
      (decl_step_reln enva)꙳ (st, Env envc, [CdlocalG lenv genv (decs ++ rest)])
        (st', Env envc', [CdlocalG lenv genv' rest]) ∧
      envc' +++ genv' = new_env +++ envc +++ genv
Proof
  Induct_on `small_eval_decs` >> rw[] >> gvs[]
  >- (qexistsl_tac [`envc`,`genv`] >> simp[]) >>
  Cases_on `r` >> gvs[combine_dec_result_def] >>
  gvs[small_eval_dec_def] >>
  qspecl_then [`enva`,`[CdlocalG lenv (envc +++ genv) (decs ++ rest)]`]
    mp_tac RTC_decl_step_reln_ctxt_weaken >>
  simp[collapse_env_def] >> disch_then drule >> simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`env'`,`lenv`,`envc +++ genv`,`enva`,`rest`]
    mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`envc''`,`genv''`] >> reverse conj_tac
  >- gvs[extend_dec_env_def] >>
  simp[Once RTC_CASES1, decl_step_reln_def, decl_step_def,
       decl_continue_def] >>
  irule (iffRL RTC_CASES_RTC_TWICE) >> goal_assum drule >> simp[]
QED

Theorem decls_prefix:
  Decls init_env (init_state (ffi:'ffi ffi_state)) P envP sP ∧
  prog_syntax_ok P ∧ sP.ffi = ffi ⇒
  ∃n dst envc genv.
    step_n start_env n
      (Dstep start_dstate (Decl (Dlocal [] (P ++ rest))) []) =
      Dstep dst (Env envc) [CdlocalG empty_dec_env genv rest] ∧
    envc +++ genv = envP ∧ dstate_rel dst sP
Proof
  rw[Decls_def, prog_syntax_ok_def] >>
  qmatch_asmsub_abbrev_tac `evaluate_dec_list s1 _ _ = (s2,_)` >>
  `evaluate_decs s1 init_env P = (s2, Rval envP)` by
    gvs[GSYM evaluate_dec_list_eq_evaluate_decs] >>
  `s1.eval_state = NONE` by simp[Abbr `s1`, init_state_def] >>
  `evaluate_decs T init_env s1 P (s2, Rval envP)` by
    simp[GSYM functional_evaluate_decs] >>
  drule (cj 2 evaluate_decs_clocked_to_unclocked) >> simp[] >>
  disch_then (qspec_then `0` assume_tac) >>
  drule (cj 2 big_dec_to_small_dec) >> simp[] >> strip_tac >>
  drule small_eval_decs_prefix >>
  disch_then (qspecl_then [`empty_dec_env`,`empty_dec_env`,`empty_dec_env`,
                           `init_env`,`rest`] mp_tac) >>
  simp[] >> strip_tac >>
  `(decl_step_reln init_env)꙳
     (s1 with clock := 0, Decl (Dlocal [] (P ++ rest)), [])
     (s2 with clock := 0, Env envc',
      [CdlocalG empty_dec_env genv' rest])` by
    (simp[Once RTC_CASES1, decl_step_reln_def, decl_step_def] >>
     simp[Once RTC_CASES1, decl_step_reln_def, decl_step_def,
          decl_continue_def]) >>
  qspecl_then [`init_env`,`s1 with clock := 0`,
      `Decl (Dlocal [] (P ++ rest))`, `[]`, `s2 with clock := 0`,
      `Env envc'`, `[CdlocalG empty_dec_env genv' rest]`, `start_dstate`,
      `Decl (Dlocal [] (P ++ rest))`] mp_tac cml_to_itree >>
  impl_tac
  >- simp[deval_rel_cases, Abbr `s1`, Abbr `s2`, dstate_rel_def,
           start_dstate_def, init_state_def] >>
  simp[deval_rel_cases] >> strip_tac >> gvs[] >>
  `init_env = start_env` by
    (qspec_then `ffi` mp_tac start_env >> simp[init_state_env_thm]) >>
  gvs[] >> qexists_tac `n` >> simp[] >>
  gvs[dstate_rel_def, Abbr `s2`]
QED
