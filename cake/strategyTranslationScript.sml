Theory strategyTranslation
Ancestors
  vatTranslation uniformStrategy strategySearch std_prelude ml_translator alist option exportEncoding
Libs
  preamble ml_translatorLib

val _ = translation_extends "vatTranslation";
val _ = use_full_type_names := false;

Triviality scenario_is_representable:
  !t. ?v. USCENARIO_TYPE t v
Proof
  Induct >> simp[USCENARIO_TYPE_def] >>
  metis_tac[IsTypeRep_def,IsTypeRep_NUM_BOOL]
QED

Triviality policy_table_is_injective:
  !xs ys v. LIST_TYPE (PAIR_TYPE NUM NUM) xs v /\ LIST_TYPE (PAIR_TYPE NUM NUM) ys v ==> xs = ys
Proof
  Induct >> gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def] >>
  PairCases_on `h` >> PairCases_on `h'` >>
  simp[PAIR_TYPE_def,NUM_def,INT_def] >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality maybe_table_is_injective:
  OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) xs v /\
  OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) ys v ==> xs = ys
Proof
  Cases_on `xs` >> Cases_on `ys` >> simp[OPTION_TYPE_def] >>
  rw[] >> gvs[] >> metis_tac[policy_table_is_injective]
QED

Triviality deterministic_return:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Theorem typed_strategy_returns_exact:
  AppReturns (USCENARIO_TYPE t) ss_solve_v (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) out)
    <=> ss_solve t = out
Proof
  `AppReturns (USCENARIO_TYPE t) ss_solve_v
     (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) (ss_solve t))`
    by simp[BETA_RULE (REWRITE_RULE [Arrow_def] ss_solve_v_thm)] >>
  reverse eq_tac >- (strip_tac >> gvs[]) >> strip_tac >>
  metis_tac[scenario_is_representable,deterministic_return,maybe_table_is_injective]
QED

Theorem translated_strategy_no_policy:
  AppReturns (USCENARIO_TYPE t) ss_solve_v (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) NONE)
    <=> ~?pol. us_holds pol t
Proof
  mp_tac ss_solve_exists >> Cases_on `ss_solve t` >>
  simp[typed_strategy_returns_exact] >> metis_tac[]
QED

(* The worker exports a finite table. Its typed ML client can instead install
   that table as a closure. Each subsequent call accepts only an observation. *)
Definition us_install_def:
  us_install t = OPTION_MAP us_policy (ss_solve t)
End

Definition us_adopt_def:
  us_adopt (row,cut) =
    if us_consistent row /\ us_holds (us_policy row) cut then SOME (us_policy row) else NONE
End

val _ = translate us_policy_def;
val _ = translate us_holds_def;
val _ = next_ml_names := ["us_install"];
val install_cert = translate us_install_def;
val _ = if null (hyp install_cert) andalso aconv (concl install_cert)
         “(USCENARIO_TYPE --> OPTION_TYPE (NUM --> NUM)) us_install us_install_v”
        then () else raise Fail "the installed policy acquired a calling precondition";
Theorem install_certificate = install_cert

val _ = next_ml_names := ["us_adopt"];
val adopt_cert = translate us_adopt_def;
val _ = if null (hyp adopt_cert) andalso aconv (concl adopt_cert)
         “(PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) USCENARIO_TYPE -->
           OPTION_TYPE (NUM --> NUM)) us_adopt us_adopt_v”
        then () else raise Fail "regrafting a policy acquired a calling precondition";
Theorem adopt_certificate = adopt_cert

(* One generated closure serves all the indistinguishable scenarios in a
   conjunction. The callee cannot learn the branch from its argument. *)
Definition us_callable_def:
  us_callable row cl <=> !key. AppReturns (NUM key) cl (NUM (us_policy row key))
End

Definition us_installed_def:
  us_installed t out <=>
    ((~?pol. us_holds pol t) /\ OPTION_TYPE (NUM --> NUM) NONE out) \/
    ?row. ss_solve t = SOME row /\ us_holds (us_policy row) t /\
      (!f. us_matches f row ==> us_holds f t) /\ OPTION_TYPE us_callable (SOME row) out
End

Theorem installed_uniform_policy:
  AppReturns (USCENARIO_TYPE t) us_install_v (us_installed t)
Proof
  `AppReturns (USCENARIO_TYPE t) us_install_v
     (OPTION_TYPE (NUM --> NUM) (us_install t))`
    by simp[BETA_RULE (ONCE_REWRITE_RULE [Arrow_def] install_certificate)] >>
  qmatch_asmsub_abbrev_tac `AppReturns _ _ Q` >>
  `!out. Q out ==> us_installed t out` suffices_by
     (fs[AppReturns_def] >> metis_tac[]) >>
  unabbrev_all_tac >> simp[us_install_def] >> Cases_on `ss_solve t`
  >- (simp[optionTheory.OPTION_MAP_DEF,us_installed_def] >>
      metis_tac[ss_solve_exists,optionTheory.IS_SOME_DEF]) >>
  drule ss_solve_guarantee >>
  simp[optionTheory.OPTION_MAP_DEF,us_installed_def,us_callable_def,OPTION_TYPE_def,Arrow_def] >>
  metis_tac[]
QED

(* A received policy may have been synthesized against another cut. Check
   this particular executable on the replacement scenario before admitting it. *)
Theorem regrafted_uniform_policy:
  AppReturns (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)) USCENARIO_TYPE (row,t))
    us_adopt_v (OPTION_TYPE us_callable
      (if us_consistent row /\ us_holds (us_policy row) t then SOME row else NONE))
Proof
  mp_tac (Q.SPEC `(row,t)`
    (BETA_RULE (ONCE_REWRITE_RULE [Arrow_def] adopt_certificate))) >>
  simp[us_adopt_def] >> Cases_on `us_consistent row /\ us_holds (us_policy row) t` >>
  simp[AppReturns_def,OPTION_TYPE_def,Arrow_def,us_callable_def]
QED

val strategy_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition strategy_ast_def:
  strategy_ast = ^(ml_progLib.get_prog strategy_state)
End
Theorem strategy_declarations =
  ml_progLib.get_Decls_thm strategy_state |> PURE_REWRITE_RULE [GSYM strategy_ast_def]
val strategy_env = List.nth (snd (strip_comb (concl strategy_declarations)), 3);
Theorem install_lookup = ml_progLib.nsLookup_conv “nsLookup ^strategy_env.v (Short «us_install»)”
Theorem adopt_lookup = ml_progLib.nsLookup_conv “nsLookup ^strategy_env.v (Short «us_adopt»)”
Theorem strategy_input_roundtrip =
  Q.INST [`ds` |-> `strategy_ast`] exportEncodingTheory.serialize_kernel_roundtrip
