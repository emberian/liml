Theory strategyDeployment
Ancestors
  strategyExecution uniformStrategyGame strategyEnactmentTotal strategyEnactment frontierReplay

(* The same partial table can be independently admitted and then given
   to a crew on a different cut.  A fiber may have more possible opponent
   replies than were present when the policy was discovered. *)
Theorem certified_row_wins_game:
  us_consistent row /\
  AppReturns (LIST_TYPE NUM
    (26::us_extension_packet row (ugs_compile view H g hist env s pay)))
    vat_wire_v (LIST_TYPE NUM [1]) /\ us_matches f row ==>
  !enemy tr w r. dg_play view (λx. f x = 1) enemy H g hist env s tr w r ==> pay tr w r
Proof metis_tac[translated_policy_certified,ugs_policy_wins]
QED

(* A PLAN certificate establishes a residual strategy.  Reopening that
   strategy under current authority has a separate exact criterion for
   the consumed tape and for every action the remaining plan can enact. *)
Theorem native_policy_reopen:
  us_consistent row /\
  AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [1]) /\
  us_matches f row /\ p = se_compile f t /\
  af_run (se_step before) db s tape (SEAt h p) ==>
  ((!enemy. ?last. se_reopen after archive grants s tape h p enemy =
                   SOME (SEAt last (SEEnd T))) <=>
    EVERY (λ(q,b). se_agrees after q) tape /\
    (!q. q IN af_reads tape ==> se_past archive grants q = db q) /\
    (!k a. se_gate p k a ==> after k = a /\ grants k a = SOME T))
Proof
  strip_tac >>
  `se_good f p` by metis_tac[translated_policy_certified,se_plan_correct] >>
  metis_tac[se_live_strategy_transfer]
QED

Definition sd_viable_def:
  sd_viable f (SEAt h p) = se_good f p /\
  sd_viable f (SERefused k a) = T
End

Triviality sd_next:
  sd_viable f s /\ af_next (se_step f) s q a = SOME v ==> sd_viable f v
Proof
  Cases_on `s` >> simp[sd_viable_def,se_step_def,af_next_def] >>
  rename1 `se_good f p` >> Cases_on `p` >>
  simp[se_good_def,se_step_def,af_next_def] >> rw[] >>
  gvs[AllCaseEqs(),sd_viable_def] >> BasicProvers.every_case_tac >>
  gvs[sd_viable_def]
QED

Triviality sd_prefix:
  !tape s v. sd_viable f s /\ af_control (se_step f) s tape = SOME v ==> sd_viable f v
Proof
  Induct >- (simp[af_control_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `af_next (se_step f) s h0 h1` >> simp[af_control_def] >>
  metis_tac[sd_next]
QED

(* A complete planning certificate continues to apply at arbitrary
   suspension depths. The deployed prefix need not itself be a returned run. *)
Theorem certified_prefix_redeployment:
  us_consistent row /\
  AppReturns (LIST_TYPE NUM (26::us_extension_packet row t)) vat_wire_v (LIST_TYPE NUM [1]) /\
  us_matches f row /\ initial = SEAt priorHistory (se_compile f t) /\
  af_run (se_step f) db initial tape (SEAt h p) ==>
  ((!enemy. ?last. se_reopen after archive grants initial tape h p enemy =
                   SOME (SEAt last (SEEnd T))) <=>
    EVERY (λ(q,b). se_agrees after q) tape /\
    (!q. q IN af_reads tape ==> se_past archive grants q = db q) /\
    (!k a. se_gate p k a ==> after k = a /\ grants k a = SOME T))
Proof
  strip_tac >>
  `se_good f (se_compile f t)` by metis_tac[translated_policy_certified,se_plan_correct] >>
  `sd_viable f (SEAt h p)` by metis_tac[af_run_def,sd_viable_def,sd_prefix] >>
  metis_tac[se_live_strategy_transfer,sd_viable_def]
QED
