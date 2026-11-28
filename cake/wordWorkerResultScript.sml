Theory wordWorkerResult
Ancestors ml_translator
Libs preamble

(* Two postconditions on one represented input describe a common result:
   evaluation starts with the same empty reference store in each proof. *)
Triviality worker_shared_result:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Theorem worker_application_exact:
  IsTypeRep pack A /\ (!a b v. B a v /\ B b v ==> a = b) /\ (A --> B) f cl ==>
  (AppReturns (A x) cl (B y) <=> f x = y)
Proof
  strip_tac >>
  `AppReturns (A x) cl (B (f x))` by fs[Arrow_def] >>
  reverse eq_tac >- (strip_tac >> gvs[]) >> strip_tac >>
  `?u. B (f x) u /\ B y u`
    by metis_tac[worker_shared_result,IsTypeRep_def] >>
  metis_tac[]
QED

Triviality worker_word_representation:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem word_worker_exact:
  (LIST_TYPE NUM --> LIST_TYPE NUM) f cl ==>
    (AppReturns (LIST_TYPE NUM ws) cl (LIST_TYPE NUM out) <=> f ws = out)
Proof
  metis_tac[worker_application_exact,worker_word_representation,
    MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)]
QED
