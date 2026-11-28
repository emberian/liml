Theory conversionFunctionExecution
Ancestors conversionFunction conversionFunctionLinkSyntax arithmetic list option pair

Theorem fc_run_graph:
  (fc_run (SUC n) env (FCVar i) = SOME v <=> oEL i env = SOME v) /\
  (fc_run (SUC n) env (FCLam A b) = SOME v <=> v = FCClosure A b env) /\
  (fc_run (SUC n) env (FCApp f x) = SOME v <=>
     ?A body captured arg. fc_run n env f = SOME (FCClosure A body captured) /\
        fc_run n env x = SOME arg /\ fc_run n (arg::captured) body = SOME v) /\
  (fc_run (SUC n) env (FCScript p) = SOME v <=> v = FCCode p) /\
  (fc_run (SUC n) env (FCAddr r) = SOME v <=> v = FCAddress r) /\
  (fc_run (SUC n) env (FCDo ref op) = SOME v <=>
     ?a. fc_run n env ref = SOME (FCAddress a) /\ v = FCCode (CFNext a op CFStop)) /\
  (fc_run (SUC n) env (FCSeq yes no) = SOME v <=>
     ?a b. fc_run n env yes = SOME (FCCode a) /\ fc_run n env no = SOME (FCCode b) /\
           v = FCCode (cf_join a b)) /\
  (fc_run (SUC n) env (FCIf ref ix w yes no) = SOME v <=>
     ?a p q. fc_run n env ref = SOME (FCAddress a) /\
       fc_run n env yes = SOME (FCCode p) /\ fc_run n env no = SOME (FCCode q) /\
       v = FCCode (CFCase a ix w p q))
Proof simp[fc_run_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem fc_run_monotone:
  !n m env t v. n <= m /\ fc_run n env t = SOME v ==> fc_run m env t = SOME v
Proof
  Induct >- simp[fc_run_def] >>
  Cases_on `m` >> simp[] >> rpt gen_tac >> Cases_on `t` >>
  simp[fc_run_graph] >> metis_tac[]
QED

Theorem fc_run_sound:
  !n env t v. fc_run n env t = SOME v ==> fc_eval env t v
Proof
  Induct >- simp[fc_run_def] >>
  (rpt gen_tac >> Cases_on `t` >> simp[fc_run_graph])
  THENL (map (fn rule => rpt strip_tac >> gvs[] >> irule rule >> metis_tac[])
             (CONJUNCTS fc_eval_rules))
QED

Triviality fc_common_two:
  fc_run n e t = SOME u /\ fc_run m f s = SOME v ==>
  ?k. fc_run k e t = SOME u /\ fc_run k f s = SOME v
Proof
  strip_tac >> qexists_tac `n + m` >> metis_tac[fc_run_monotone,DECIDE ``n<=n+m /\ m<=n+m``]
QED

Theorem fc_run_complete:
  !env term v. fc_eval env term v ==> ?n. fc_run n env term = SOME v
Proof
  ho_match_mp_tac fc_eval_ind >> rpt conj_tac >> rpt strip_tac >>
  TRY (qexists_tac `SUC 0` >> simp[fc_run_graph] >> NO_TAC)
  >- (qexists_tac `SUC (n + n' + n'')` >> simp[fc_run_graph] >>
      qexistsl_tac [`A`,`term''`,`captured`,`v`] >> rpt conj_tac >>
      irule fc_run_monotone >> first_assum (irule_at Any) >> decide_tac)
  >- (qexists_tac `SUC n` >> simp[fc_run_graph])
  >- (qexists_tac `SUC (n+n')` >> simp[fc_run_graph] >>
      qexistsl_tac [`a`,`b`] >> simp[] >> rpt conj_tac >>
      irule fc_run_monotone >> first_assum (irule_at Any) >> decide_tac) >>
  qexists_tac `SUC (n+n'+n'')` >> simp[fc_run_graph] >> rpt conj_tac >>
  irule fc_run_monotone >> first_assum (irule_at Any) >> decide_tac
QED

Theorem fc_eval_fuel:
  fc_eval env term v <=> ?n. fc_run n env term = SOME v
Proof metis_tac[fc_run_sound,fc_run_complete]
QED

Theorem fc_eval_deterministic:
  fc_eval env term u /\ fc_eval env term v ==> u = v
Proof metis_tac[fc_eval_fuel,fc_common_two,SOME_11]
QED
