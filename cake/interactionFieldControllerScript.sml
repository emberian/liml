Theory interactionFieldController
Ancestors interactionFieldRun interactionFieldNative fieldJournalExecution
          fieldRegraftFlight list pair option pred_set

(* The controller reads the ordered pairs of published worker responses.
   Neither successive choices nor the initial history need share a cut. *)
Definition ifw_control_def:
  ifw_control machine controller 0 (gift : (num # num # num) list) hist past = SOME [] /\
  ifw_control machine controller (SUC n) gift hist past =
    case controller hist of NONE => SOME [] | SOME (fs,x) =>
      OPTION_BIND (ifw_exchange machine (gift ++ fs) past x)
        (λv. OPTION_MAP (CONS v)
          (ifw_control machine controller n gift (hist ++ [v]) (past ++ [x])))
End

Definition ifw_control_plan_def:
  ifw_control_plan G env a p flight r need controller 0 hist past = SOME ([],[]) /\
  ifw_control_plan G env a p flight r need controller (SUC n) hist past =
    case controller hist of NONE => SOME ([],[]) | SOME (fs,x) =>
      OPTION_BIND (ifw_plan_turn G env a p flight r need past fs x)
        (λ(debt,v). ifw_join (SOME (debt,v))
          (ifw_control_plan G env a p flight r need controller n (hist ++ [v]) (past ++ [x])))
End

(* The continuation uses the exact output returned by the funded turn.
   Discharging both debts after joining is equivalent to checking each
   debt as the corresponding result becomes available. *)
Triviality ifw_control_bind:
  ifw_discharge gift
    (OPTION_BIND turnCert (λ(d,v). ifw_join (SOME (d,v)) (continueCert v))) =
  OPTION_BIND (ifw_discharge gift turnCert)
    (λv. OPTION_MAP (CONS v) (ifw_discharge gift (continueCert v)))
Proof
  Cases_on ‘turnCert’ >> simp[ifw_discharge_def] >> PairCases_on ‘x’ >>
  simp[ifw_join_paid,ifw_cons_def,ifw_discharge_def] >> rw[]
QED

Theorem ifw_control_exact:
  !n hist past. frg_flight flight a = SOME (G,env,origin,r,need) ==>
    ifw_control (fj_machine a p flight) controller n gift hist past =
    ifw_discharge gift (ifw_control_plan G env a p flight r need controller n hist past)
Proof
  Induct >> simp[ifw_control_plan_def,ifw_control_def,ifw_discharge_def] >>
  rpt gen_tac >> strip_tac >> Cases_on ‘controller hist’ >> simp[ifw_discharge_def] >>
  PairCases_on ‘x’ >> simp[ifw_control_bind] >>
  drule ifw_exchange_exact >> simp[]
QED

(* The controller and the observed replies reconstruct the concrete sequence
   of cuts and submitted values. A zero budget or an explicit stop consumes
   no further moves, and a requested move requires a published reply. *)
Definition ifw_control_path_def:
  (ifw_control_path controller 0 hist routeTape trace <=> routeTape = [] /\ trace = []) /\
  (ifw_control_path controller (SUC n) hist routeTape trace <=>
    case controller hist of NONE => routeTape = [] /\ trace = [] | SOME action =>
      ?v vs rest. routeTape = action::rest /\ trace = v::vs /\
                  ifw_control_path controller n (hist ++ [v]) rest vs)
End

Theorem ifw_control_worker:
  !n hist past trace.
    ifw_control (fj_machine a p flight) controller n gift hist past = SOME trace <=>
    ?routeTape. ifw_control_path controller n hist routeTape trace /\
                ifw_execution a p flight gift past routeTape trace
Proof
  Induct >> simp[ifw_control_path_def,ifw_control_def,ifw_execution_exact,ifw_run_def] >>
  rpt gen_tac >> Cases_on ‘controller hist’ >> simp[ifw_run_def] >>
  PairCases_on ‘x’ >> fs[ifw_execution_exact,PULL_EXISTS,ifw_run_def,ifw_cons_def] >>
  Cases_on ‘ifw_exchange (fj_machine a p flight) (gift ++ x0) past x1’ >>
  simp[] >> Cases_on ‘trace’ >> simp[OPTION_MAP_EQ_SOME,PULL_EXISTS] >> metis_tac[]
QED

Theorem ifw_control_certifies:
  frg_flight flight a = SOME (G,env,origin,r,need) /\
  ifw_control_plan G env a p flight r need controller n hist past = SOME (debt,expected) ==>
  !gift trace.
    ((?routeTape. ifw_control_path controller n hist routeTape trace /\
               ifw_execution a p flight gift past routeTape trace) <=>
     set debt SUBSET set gift /\ trace = expected)
Proof
  strip_tac >> drule ifw_control_exact >> disch_then (fn th =>
    rewrite_tac[GSYM ifw_control_worker,th]) >>
  simp[ifw_discharge_def] >> rpt gen_tac >> rw[] >> metis_tac[]
QED

(* A controller may have authority over only a subset of all facts.
   This condition includes structural refusal and an unpayable exact debt. *)
Theorem ifw_control_authority:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
  ((?gift trace routeTape. set gift SUBSET donors /\
      ifw_control_path controller n hist routeTape trace /\ ifw_execution a p flight gift past routeTape trace) <=>
   ?debt expected. ifw_control_plan G env a p flight r need controller n hist past = SOME (debt,expected) /\
                   set debt SUBSET donors)
Proof
  strip_tac >>
  ‘(?gift trace routeTape. set gift SUBSET donors /\
      ifw_control_path controller n hist routeTape trace /\ ifw_execution a p flight gift past routeTape trace) <=>
   ?gift trace. set gift SUBSET donors /\
     ifw_discharge gift (ifw_control_plan G env a p flight r need controller n hist past) = SOME trace’
    by metis_tac[ifw_control_worker,ifw_control_exact] >>
  pop_assum SUBST1_TAC >>
  Cases_on ‘ifw_control_plan G env a p flight r need controller n hist past’ >>
  simp[ifw_discharge_def] >> PairCases_on ‘x’ >> simp[ifw_discharge_def,AllCaseEqs()] >>
  metis_tac[SUBSET_REFL,SUBSET_TRANS]
QED

Theorem ifw_control_unique_path:
  !n hist xs ys trace. ifw_control_path controller n hist xs trace /\
    ifw_control_path controller n hist ys trace ==> xs = ys
Proof
  Induct >> simp[ifw_control_path_def] >> rpt gen_tac >> Cases_on ‘controller hist’ >>
  simp[] >> Cases_on ‘trace’ >> simp[] >> metis_tac[]
QED

Theorem ifw_control_blocked:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
  (ifw_control_plan G env a p flight r need controller n hist past = NONE <=>
     !gift trace routeTape. ifw_control_path controller n hist routeTape trace ==>
       ~ifw_execution a p flight gift past routeTape trace)
Proof
  strip_tac >>
  mp_tac (Q.INST [‘donors’ |-> ‘UNIV’] ifw_control_authority) >>
  simp[] >> Cases_on ‘ifw_control_plan G env a p flight r need controller n hist past’ >>
  simp[] >> metis_tac[PAIR]
QED

(* Spending less than the budget proves that the controller actually stopped
   on the published prefix. At the budget boundary it may still request work. *)
Theorem ifw_control_budget:
  !n hist routeTape trace. ifw_control_path controller n hist routeTape trace ==>
    LENGTH routeTape = LENGTH trace /\ LENGTH trace <= n /\
    (LENGTH trace < n ==> controller (hist ++ trace) = NONE)
Proof
  Induct >> simp[ifw_control_path_def] >> rpt gen_tac >> Cases_on ‘controller hist’ >>
  simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> pure_rewrite_tac[GSYM APPEND_ASSOC,APPEND] >> simp[]
QED
