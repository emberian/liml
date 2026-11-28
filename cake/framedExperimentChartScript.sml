Theory framedExperimentChart
Ancestors
  replyExperimentChart framedFutureCommit framedFutureGuard framedFutureFilling framedFuture
  framedFutureObservation holeFutureWords replyProtocolService
  replyProtocolObservation residentCalculus requestTransport dependentFrameDemand list pred_set

(* All rows run strictly. Keep the complete valuation sequence so the vat
   can replay a chart even if the forecast ignores one of its components. *)
Definition fec_history_def:
  fec_history [] w = [w] /\
  fec_history ((m,ts)::cs) w = w :: fec_history cs (rch_values ts w)
End

Definition fec_evaluate_def:
  fec_evaluate fs n w [] = (if LENGTH w = n then SOME [w] else NONE) /\
  fec_evaluate fs n w ((m,ts)::cs) =
    if m <> n \/ LENGTH w <> n then NONE else
    case fff_collect fs n w ts of NONE => NONE
    | SOME v => OPTION_MAP (CONS w) (fec_evaluate fs (LENGTH ts) v cs)
End

Theorem fec_evaluate_exact:
  !cs n w. fec_evaluate fs n w cs =
    if LENGTH w = n /\ rch_check fs n cs then SOME (fec_history cs w) else NONE
Proof
  Induct >> simp[fec_evaluate_def,fec_history_def,rch_check_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[fec_evaluate_def,fec_history_def,rch_check_def] >>
  Cases_on `LENGTH w = n` >> Cases_on `h0 = n` >> gvs[fff_collect_answer,rch_values_def] >>
  rw[] >> gvs[]
QED

Theorem fec_history_nonempty[simp]:
  !cs w. fec_history cs w <> []
Proof Cases >> simp[fec_history_def] >> rpt gen_tac >> PairCases_on `h` >> simp[fec_history_def]
QED

Theorem fec_history_target:
  !cs w. LAST (fec_history cs w) = rch_run cs w
Proof
  Induct >> simp[fec_history_def,rch_run_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[fec_history_def,rch_run_def,LAST_CONS_cond]
QED

Theorem fec_history_append:
  !cs w. fec_history (cs ++ tail) w =
       FRONT (fec_history cs w) ++ fec_history tail (rch_run cs w)
Proof
  Induct >> simp[fec_history_def,rch_run_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[fec_history_def,rch_run_def] >>
  Cases_on `fec_history cs (rch_values h1 w)` >> fs[FRONT_CONS] >> metis_tac[fec_history_nonempty]
QED

Definition fec_admit_def:
  fec_admit fs pin n slots event proof k cs w value <=>
    rch_arity k cs = n /\ ?trace.
      fec_evaluate fs k w cs = SOME trace /\ ffx_admit fs pin n slots event proof (LAST trace) value
End

Theorem fec_admit_exact:
  fec_admit fs pin n slots event proof k cs w value <=>
    LENGTH w = k /\ rch_arity k cs = n /\ rch_check fs k cs /\
    ffg_guard fs pin n slots event proof /\
    ?rest. fff_project fs n (rch_run cs w) slots = SOME (value::rest)
Proof simp[fec_admit_def,fec_evaluate_exact,ffx_admit_exact] >> rw[] >> simp[fec_history_target] >> metis_tac[]
QED

Theorem fec_recut:
  fec_admit old pin n slots event proof k cs w value ==>
  (fec_admit fresh pin n slots event proof k cs w value <=>
   ffg_guard fresh pin n slots event proof /\
   set (rch_debts cs ++ FLAT (MAP rc_facts slots)) SUBSET set fresh)
Proof
  simp[fec_admit_def,fec_evaluate_exact] >> strip_tac >>
  gvs[AllCaseEqs(),fec_history_target] >>
  drule (SPEC_ALL rch_recut) >> drule (SPEC_ALL ffx_recut_exact) >>
  simp[fec_history_target,SUBSET_DEF,MEM_FLAT,MEM_MAP] >> metis_tac[]
QED

(* Removing an unused coordinate by substitution preserves the numeric
   answer. It may remove a real earlier grant; the strict journal keeps it. *)
Definition fec_discarding_def:
  fec_discarding = [(1n,[RVar 0; RLet (RKnown 8 13 21) (RLit 0)]); (2,[RVar 0])]
End

Theorem fec_discarded_coordinate:
  rch_values (rch_flat 1 fec_discarding) [u] = [u] /\
  fec_evaluate ([(8,13,21)]) 1 [u] fec_discarding = SOME [[u];[u;0];[u]] /\
  fec_evaluate [] 1 [u] fec_discarding = NONE
Proof EVAL_TAC
QED
(* The order of the reply is observable. As in df_missing, repeated
   obligations retain their last source occurrence across chart components. *)
Theorem fec_repair_order:
  let a = RKnown 2 7 3; b = RKnown 2 7 4;
      cs = [(1n,[RLet a (RLit 0); RLet b (RLet a (RLit 0))])] in
    rch_formed 1 cs /\
    df_missing [] (rch_debts cs) = [(2,7,4);(2,7,3)] /\
    df_missing [(2,7,3)] (rch_debts cs) = [(2,7,4)]
Proof EVAL_TAC
QED
