Theory interactionFieldIngressAudit
Ancestors interactionFieldIngress interactionFieldIngressLedger
          interactionResidentContinuation interactionResidentAdequacy interactionResidentReplayWire
          interactionResidentReplay interactionResidentCodec interactionResidentWords interactionResidentParts
          interactionResident list rich_list alist pair option pred_set

(* A right attaches to the answering control and the full outer message.
   Keep every successful occurrence in order, even when a control loops. *)
Definition ifa_used_def:
  ifa_used rows = MAP (λ(before,input,receipt,after). (FST before,ifg_message input))
                      (ifl_commits rows)
End

Triviality ifa_wire_step:
  rrx_wire (3::pc::(iwr_code flat ++ iwr_msg m)) = rrc_step pc (flat,m)
Proof metis_tac[REWRITE_RULE [ira_call_exact] ira_step]
QED

Triviality ifa_fits:
  rr_advance flat pc m = SOME t ==> rrt_fits flat pc m
Proof
  Cases_on `m` >> simp[rr_advance_def,rr_offer_def,rrt_fits_def] >>
  Cases_on `oEL pc flat` >> simp[] >> Cases_on `x` >> simp[rr_reply_def] >>
  rw[] >> gvs[]
QED

Triviality ifa_step:
  ifg_machine flat pc m = (side,t) /\ ifg_ready side ==>
   rr_advance flat pc m = SOME t /\ rrt_fits flat pc m
Proof
  simp[ifg_machine_def,ifa_wire_step,rrc_step_def,LET_THM] >>
  Cases_on `rr_valid flat` >> simp[ifg_ready_def] >>
  Cases_on `rr_advance flat pc m` >> simp[] >>
  Cases_on `rr_offer flat x` >> simp[irac_resume_pc_def] >>
  rw[] >> gvs[irac_resume_pc_def] >> metis_tac[ifa_fits]
QED

Triviality ifa_turn:
  ifg_turn judge (ifg_machine flat) (pc,past,tape) i = (r,SOME (t,ys,ms)) ==>
  rr_advance flat pc (ifg_message i) = SOME t /\ rrt_fits flat pc (ifg_message i) /\
  ms = tape ++ [ifg_message i]
Proof
  strip_tac >> drule ifg_atomic_update >> strip_tac >> Cases_on `i` >>
  gvs[ifg_commit_exact] >> metis_tac[ifa_step]
QED

Theorem ifa_segment:
  !inputs pc past tape rows t ys ms.
    ifl_run (ifg_turn judge (ifg_machine flat)) (pc,past,tape) inputs = (rows,t,ys,ms) ==>
    ms = tape ++ MAP SND (ifa_used rows) /\
    rrt_path (rrt_fits flat) (rr_advance flat) pc (MAP SND (ifa_used rows)) =
       SOME (t,ifa_used rows)
Proof
  Induct >- simp[ifl_run_def,ifa_used_def,ifl_commits_def,rrt_path_def] >>
  rpt gen_tac >> Cases_on `ifg_turn judge (ifg_machine flat) (pc,past,tape) h` >>
  Cases_on `r` >> simp[ifl_run_def,LET_THM]
  >- (Cases_on `ifl_run (ifg_turn judge (ifg_machine flat)) (pc,past,tape) inputs` >>
      PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
      fs[ifa_used_def,ifl_commits_def] >> metis_tac[])
  >> PairCases_on `x` >>
  Cases_on `ifl_run (ifg_turn judge (ifg_machine flat)) (x0,x1,x2) inputs` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  qpat_x_assum `!pc past tape rows t ys ms. _`
     (qspecl_then [`x0`,`x1`,`x2`,`q'`,`r0`,`r1`,`ms`] mp_tac) >>
  simp[] >> strip_tac >> drule ifa_turn >> strip_tac >>
  fs[ifa_used_def,ifl_commits_def,rrt_path_def] >> gvs[]
QED

Triviality ifa_path_append:
  !old entry mid prev. rrt_path fits adv entry old = SOME(mid,prev) ==>
    !rest last used. rrt_path fits adv mid rest = SOME(last,used) ==>
       rrt_path fits adv entry (old ++ rest) = SOME(last,prev ++ used)
Proof
  Induct >- (simp[rrt_path_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `fits entry h` >> simp[rrt_path_def] >>
  Cases_on `adv entry h` >> simp[] >>
  Cases_on `rrt_path fits adv x old` >> simp[] >> PairCases_on `x'` >> simp[] >>
  rpt strip_tac >> gvs[] >> res_tac >> simp[]
QED

(* The new custodian may change all rights. The full journal is replayable
   from the original entry, and exact re-audit is the union of the two
   occurrence sets. Held offers have no occurrence in the authority query. *)
Theorem ifa_recut:
  rrt_audit flat entry allowed tape = RRTDone pc /\
  ifl_run (ifg_turn judge (ifg_machine flat)) (pc,past,tape) inputs = (rows,t,ys,ms) ==>
  ?prev. rrt_path (rrt_fits flat) (rr_advance flat) entry tape = SOME(pc,prev) /\
    rrt_path (rrt_fits flat) (rr_advance flat) entry ms = SOME(t,prev ++ ifa_used rows) /\
    rrt_replay flat entry ms = RRTDone t /\
    !fresh. (rrt_audit flat entry fresh ms = RRTDone t <=>
             set prev UNION set (ifa_used rows) SUBSET set fresh)
Proof
  strip_tac >> drule ifa_segment >> strip_tac >>
  fs[rrt_audit_exact] >>
  qpat_x_assum `rrt_path _ _ entry tape = _`
    (fn th => mp_tac (MATCH_MP (SPEC_ALL ifa_path_append) th)) >>
  disch_then (qspecl_then [`MAP SND (ifa_used rows)`,`t`,`ifa_used rows`] mp_tac) >>
  simp[] >> strip_tac >> simp[rrt_replay_exact]
QED

Theorem ifa_readmit:
  irac_readmit flat entry allowed tape pc /\
  ifl_run (ifg_turn judge (ifg_machine flat)) (pc,past,tape) inputs = (rows,t,ys,ms) ==>
  ?prev. rrt_path (rrt_fits flat) (rr_advance flat) entry tape = SOME(pc,prev) /\
    ira_call (5::entry::(iwr_code flat ++ iwr_list iwr_msg ms)) [1;t] /\
    !fresh. (irac_readmit flat entry fresh ms t <=>
             set prev UNION set (ifa_used rows) SUBSET set fresh)
Proof
  pure_rewrite_tac[irac_readmit_def,GSYM (CONJUNCT1 rrx_result_def),ira_audit,ira_reopen] >>
  metis_tac[ifa_recut]
QED
