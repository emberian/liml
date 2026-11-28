Theory interactionDemandExecution
Ancestors interactionDemand interactionResidentAdequacy interactionResidentDelivery
          interactionResidentReplayWire interactionResidentReplay interactionResidentWords
          interactionResidentParts list
Libs preamble

(* An occurrence-sensitive resident that must catch up can retain an actual
   transcript. The native audit validates the old prefix again at the
   destination and checks the new suffix starting at precisely the saved PC. *)
Theorem wake_replays_from_saved_control:
  ira_call (6::entry::(iwr_code code ++
      (iwr_list (iwr_pair iwr_word iwr_msg) old ++ iwr_list iwr_msg past)))
    (rrx_result (RRTDone mid)) /\
  rrt_path (rrt_fits code) (rr_advance code) entry past = SOME(mid,used) ==>
  (ira_call (6::entry::(iwr_code code ++
      (iwr_list (iwr_pair iwr_word iwr_msg) fresh ++ iwr_list iwr_msg (past ++ future))))
     (rrx_result (RRTDone dest)) <=>
   set used SUBSET set fresh /\
   rrt_scan code (\pc msg. MEM (pc,msg) fresh) (LENGTH past) mid future = RRTDone dest)
Proof
  simp[ira_audit] >> metis_tac[rrt_audit_then]
QED

Theorem native_latest_click_is_insufficient:
  ira_call (5::0::(iwr_code demand_click_code ++ iwr_list iwr_msg [demand_click]))
           (rrx_result (RRTDone 1)) /\
  ira_call (5::0::(iwr_code demand_click_code ++ iwr_list iwr_msg [demand_click;demand_click]))
           (rrx_result (RRTDone 2)) /\
  rr_offer demand_click_code 1 <> rr_offer demand_click_code 2
Proof simp[ira_reopen,repeated_event_needs_its_history]
QED
