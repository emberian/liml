Theory endpointWeaveResult
Ancestors endpointForkScheduler endpointObservation endpointCustodySchedule endpointCustody list option pred_set

(* Erasing the peeks leaves a genuine custody shuffle. This transfers
   the writer-overlay result even for logs whose peeks prohibit either
   contiguous concatenation. *)
Theorem ewr_weave_consumes:
  !ss xs ys zs. ef_weave ss xs ys = SOME zs ==>
    ec_shuffle (eo_consumes xs) (eo_consumes ys) (eo_consumes zs)
Proof
  Induct
  >- (simp[ef_weave_def] >> rpt gen_tac >> BasicProvers.every_case_tac >>
      gvs[] >> metis_tac[ec_shuffle_rules]) >>
  Cases_on `h` >> rpt gen_tac
  >- (Cases_on `xs` >> simp[ef_weave_def] >>
      Cases_on `ef_weave ss t ys` >> simp[] >> rw[] >>
      Cases_on `h` >> simp[] >> metis_tac[ec_shuffle_rules])
  >> Cases_on `ys` >> simp[ef_weave_def] >>
     Cases_on `ef_weave ss xs t` >> simp[] >> rw[] >>
     Cases_on `h` >> simp[] >> metis_tac[ec_shuffle_rules]
QED

Theorem ewr_weave_result:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  ef_weave ss xs ys = SOME zs /\ eo_run live delta zs b = SOME final ==>
  DISJOINT (eo_writes xs) (eo_writes ys) /\
  final = ec_overlay (eo_writes ys) right left
Proof
  simp[eo_writes_def] >> strip_tac >>
  imp_res_tac ewr_weave_consumes >>
  imp_res_tac eo_run_consumes >>
  metis_tac[ec_shuffle_requires_disjoint,ec_disjoint_shuffle,SOME_11]
QED

Theorem ewr_all_successes_agree:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  ef_play live delta first xs ys b = SOME u /\ ef_play live delta second xs ys b = SOME v ==>
  u = v
Proof
  simp[ef_play_def] >> rpt strip_tac >> BasicProvers.every_case_tac >>
  gvs[] >> metis_tac[ewr_weave_result]
QED
