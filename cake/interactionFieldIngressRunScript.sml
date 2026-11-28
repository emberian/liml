Theory interactionFieldIngressRun
Ancestors interactionFieldIngress interactionFieldIngressLedger
  interactionResidentContinuation interactionResidentStack interactionResidentMount
  interactionResident interactionResidentCodec interactionResidentAdequacy
  interactionResidentWords fieldJournalExecution list option pair pred_set combin

(* Common input lineage for the field's scalar history and the resident's
   full messages. The projections may start with unrelated old archives. *)
Triviality ifgr_growth_step:
  !s i r t. ifg_turn judge step (s : 's # num list # rr_msg list) i =
        (r,SOME (t : 's # num list # rr_msg list)) ==>
    (FST o SND) t = (FST o SND) s ++ [(ifg_value o FST o SND) (s,i,r,t)] /\
    (SND o SND) t = (SND o SND) s ++ [(ifg_message o FST o SND) (s,i,r,t)]
Proof simp[FORALL_PROD] >> metis_tac[ifg_atomic_update]
QED

Theorem ifgr_account:
  ifl_run (ifg_turn judge step) ((s:'s),past,tape) inputs = (rows,(t,later,history)) ==>
  later = past ++ MAP (λ(before,i,r,after). ifg_value i) (ifl_commits rows) /\
  history = tape ++ MAP (λ(before,i,r,after). ifg_message i) (ifl_commits rows)
Proof
  mp_tac (Q.SPECL [`inputs`,`(s,past,tape)`,`rows`,`(t,later,history)`]
    (MATCH_MP ifl_account ifgr_growth_step)) >>
  simp[o_DEF,LAMBDA_PROD]
QED

Triviality ifgr_turn_sim:
  rr_valid flat /\ irm_implements get send good pack flat ==>
  ifl_sim (λ(s,past,tape). good s) (ifg_pack pack)
    (ifg_turn judge (irac_action get send pack)) (ifg_turn judge (ifg_machine flat))
Proof
  simp[ifl_sim_def,FORALL_PROD,ifg_pack_def] >> metis_tac[ifg_turn_source]
QED

Theorem ifgr_source_run:
  rr_valid flat /\ irm_implements get send good pack flat /\ good s /\
  ifl_run (ifg_turn judge (irac_action get send pack)) (s,past,tape) inputs =
    (rows,(t,later,history)) ==>
  ifl_run (ifg_turn judge (ifg_machine flat)) (pack s,past,tape) inputs =
    (MAP (ifl_map_row (ifg_pack pack)) rows,(pack t,later,history)) /\ good t
Proof
  strip_tac >>
  `ifl_sim (λ(s,past,tape). good s) (ifg_pack pack)
    (ifg_turn judge (irac_action get send pack)) (ifg_turn judge (ifg_machine flat))`
    by (irule ifgr_turn_sim >> simp[]) >>
  pop_assum (mp_tac o MATCH_MP ifl_run_sim) >>
  disch_then (qspecl_then [`inputs`,`(s,past,tape)`,`rows`,`(t,later,history)`] mp_tac) >>
  simp[ifg_pack_def]
QED

Triviality ifgr_valid_install:
  !ws code flat. rr_install code ws = SOME flat ==> rr_valid flat
Proof
  Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

(* Native readmission identifies every private wire control present at the
   pin. Each later input carries its own cuts and ticket. Refused rounds
   remain in the journal and the two committed histories agree literally. *)
Theorem ifgr_readmitted_run:
  irac_install c ws e flat start /\ irac_readmit flat start allow tape pc /\
  ifl_run (ifg_turn judge (irac_action (irs_offer c ws) (irs_send c ws) (irs_address ws)))
    (irs_unpack ws pc,past,tape) inputs = (rows,(t,later,history)) ==>
  ifl_run (ifg_turn judge (ifg_machine flat)) (pc,past,tape) inputs =
    (MAP (ifl_map_row (ifg_pack (irs_address ws))) rows,(irs_address ws t,later,history)) /\
  irs_fits (LENGTH c) ws t /\ irs_unpack ws (irs_address ws t) = t
Proof
  strip_tac >>
  `rr_install c ws = SOME flat` by metis_tac[irac_install_exact] >>
  `irs_fits (LENGTH c) ws (irs_unpack ws pc) /\ irs_address ws (irs_unpack ws pc) = pc`
      by metis_tac[irac_readmit_source] >>
  `rr_valid flat` by metis_tac[ifgr_valid_install] >>
  drule irs_installed >> strip_tac >>
  drule_all ifgr_source_run >> simp[] >> metis_tac[irs_recover]
QED

(* Each row addresses its own issuing cut, control, request and prior field
   history. A later request may submit a different cut over the same prefix. *)
Definition ifr_row_calls_def:
  ifr_row_calls a p flight flat ((pc,past,tape),IFGInput fs ticket port tag x,receipt,next) <=>
    ifg_calls (ifg_32 a p flight fs past)
      (ira_call (3::pc::(iwr_code flat ++ iwr_msg (RRMsg port tag [x]))))
      ticket x receipt
End

Triviality ifr_issued_calls:
  !s input receipt next.
  ifg_turn (fj_machine a p flight) (ifg_machine flat) s input = (receipt,next) ==>
  ifr_row_calls a p flight flat (s,input,receipt,next)
Proof
  rpt gen_tac >> PairCases_on `s` >> Cases_on `input` >>
  simp[ifr_row_calls_def] >> metis_tac[ifg_calls_exact,FST]
QED

Theorem ifr_run_calls:
  ifl_run (ifg_turn (fj_machine a p flight) (ifg_machine flat))
          initial inputs = (rows,final_state) ==>
  MAP (λ(before,input,receipt,next). input) rows = inputs /\
  EVERY (ifr_row_calls a p flight flat) rows
Proof
  strip_tac >> drule ifl_run_journal >> strip_tac >> asm_rewrite_tac[] >>
  fs[EVERY_MEM] >> gen_tac >> strip_tac >> rename1 `MEM row rows` >>
  qpat_x_assum `!x. MEM x rows ==> _` (qspec_then `row` mp_tac) >>
  PairCases_on `row` >> simp[] >> metis_tac[ifr_issued_calls]
QED

Theorem ifr_run_call_at:
  ifl_run (ifg_turn (fj_machine a p flight) (ifg_machine flat))
          initial inputs = (rows,final_state) /\ n < LENGTH inputs /\
  EL n rows = ((pc,past,tape),IFGInput fs ticket port tag x,receipt,next) ==>
  EL n inputs = IFGInput fs ticket port tag x /\
  ifg_calls (ifg_32 a p flight fs past)
    (ira_call (3::pc::(iwr_code flat ++ iwr_msg (RRMsg port tag [x]))))
    ticket x receipt
Proof
  strip_tac >> drule ifr_run_calls >> strip_tac >>
  `n < LENGTH rows` by metis_tac[LENGTH_MAP] >>
  qpat_x_assum `EVERY _ rows` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `n` mp_tac) >>
  qpat_x_assum `MAP _ rows = inputs` (fn th => rewrite_tac[GSYM th]) >>
  simp[EL_MAP,ifr_row_calls_def]
QED
