Theory interactionFieldIngressCut
Ancestors interactionFieldIngress interactionFieldIngressTicket fieldJournalExecution
  fieldJournal fieldRegraftFlight replyProtocolObservation replyProtocolService
  framedFuture dependentFrame interactionResident list pred_set option pair

Triviality ifg_open_descriptor:
  rpo_at fs desc = RPOOpen e <=>
    ?ds. desc = SOME(e,ds) /\ set ds SUBSET set fs
Proof
  Cases_on `desc` >> TRY (PairCases_on `x`) >>
  simp[rpo_at_def,NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >>
  rw[] >> metis_tac[]
QED

Triviality ifg_wait_tag:
  (?rest. out = 8::rest) <=> ift_is_wait out
Proof Cases_on `out` >> simp[ift_is_wait_def]
QED

(* The quoted bytes and the current predicate must match at the same cut. *)
Theorem ifg_waits_at_pin:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ifg_waits (fj_machine a p flight fs past []) ticket <=>
   ?addr. ticket = ift_ticket r addr a past p flight /\
         rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField addr))
Proof
  simp[fj_machine_def,rp_packet_decodes,GSYM ift_poll_def,ifg_waits_def,ifg_wait_tag] >>
  metis_tac[ift_poll_wait_exact,ift_is_wait_exact]
QED

Triviality ifg_funded_success:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (fj_success (fj_machine a p flight fs past xs) <=>
   ?event. rpo_at fs (rpo_describe G env p (past ++ xs)) = RPOOpen event)
Proof
  pure_rewrite_tac[fj_machine_def,rp_packet_decodes,GSYM ift_commits_def] >>
  metis_tac[ift_commits_exact]
QED

(* On an arbitrary replacement cut, either the pending field or the reply
   can lose necessary evidence. The ticket and resident side must also agree. *)
Theorem ifg_recut_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  rpo_describe G env p past = SOME (RPOField addr,front) /\
  rpo_describe G env p (past ++ [x]) = SOME (event,debt) ==>
  (IS_SOME (SND (ifg_turn (fj_machine a p flight) step (s,past,tape)
      (IFGInput fs ticket port tag x))) <=>
   ticket = ift_ticket r addr a past p flight /\
   ifg_ready (FST (step s (RRMsg port tag [x]))) /\
   set front SUBSET set fs /\ set debt SUBSET set fs)
Proof
  strip_tac >>
  drule_all (Q.INST [`xs` |-> `[x]`,`past` |-> `past`] ifg_funded_success) >>
  drule_all (Q.INST [`past` |-> `past`,`ticket` |-> `ticket`] ifg_waits_at_pin) >>
  rpt strip_tac >> fs[ifg_open_descriptor] >>
  simp[ifg_commits_at] >> metis_tac[]
QED

Triviality ifg_new_debt:
  set debt SUBSET set (gift ++ base) <=>
  set (FILTER (λf. ~ MEM f base) debt) SUBSET set gift
Proof simp[SUBSET_DEF,MEM_FILTER,MEM_APPEND] >> metis_tac[]
QED

(* A previously issued ticket can be reused verbatim after growth. Exactly
   the remaining facts of the actual successor branch must be donated.
   Any stale ticket, refused side preparation, or uncovered fact blocks
   the joint commit for every donation satisfying the other conditions. *)
Theorem ifg_growth_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  rpo_at base (rpo_describe G env p past) = RPOOpen (RPOField addr) /\
  rpo_describe G env p (past ++ [x]) = SOME (event,debt) ==>
  (IS_SOME (SND (ifg_turn (fj_machine a p flight) step (s,past,tape)
      (IFGInput (gift ++ base) ticket port tag x))) <=>
   ticket = fj_machine a p flight base past [] /\
   ifg_ready (FST (step s (RRMsg port tag [x]))) /\
   set (FILTER (λf. ~ MEM f base) debt) SUBSET set gift)
Proof
  strip_tac >>
  `fj_machine a p flight base past [] = ift_ticket r addr a past p flight` by
     metis_tac[ift_poll_wait_exact,ift_poll_def,fj_machine_def,rp_packet_decodes] >>
  fs[ifg_open_descriptor] >>
  `set need SUBSET set (gift ++ base) /\ set ds SUBSET set (gift ++ base)`
    by (fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  drule_all (Q.INST [`fs` |-> `gift ++ base`] ifg_recut_exact) >>
  simp[ifg_new_debt] >> metis_tac[ifg_new_debt]
QED

(* A refused commit reports the unpaid successor facts in the carried
   execution's order. The tentative local side state is not installed. *)
Theorem ifg_unpaid_receipt:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField addr) /\
  rpo_describe G env p (past ++ [x]) = SOME (event,debt) /\
  step s (RRMsg port tag [x]) = (side,t) /\ ifg_ready side /\
  holes = FILTER (λf. ~ MEM f fs) debt /\ holes <> [] ==>
  let ticket = ift_ticket r addr a past p flight in
  ifg_turn (fj_machine a p flight) step (s,past,tape) (IFGInput fs ticket port tag x) =
    (IFGField ticket side (df_facts_report holes),NONE)
Proof
  strip_tac >>
  `fj_machine a p flight fs past [] = ift_ticket r addr a past p flight`
    by metis_tac[ift_poll_wait_exact,ift_poll_def,fj_machine_def,rp_packet_decodes] >>
  `FILTER (λf. ~MEM f fs) debt <> []` by metis_tac[] >>
  `rpo_at fs (rpo_describe G env p (past ++ [x])) = RPONeeds holes` by simp[rpo_at_def,NULL_EQ] >>
  `fj_machine a p flight fs past [x] = df_facts_report holes`
    by metis_tac[ift_resume_render,ff_render_def,fj_machine_def,rp_packet_decodes] >>
  simp[ifg_turn_def,LET_THM,ifg_waits_def,ift_ticket_def,fj_success_def,df_facts_report_def]
QED
