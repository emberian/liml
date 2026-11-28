Theory membraneEventExecution
Ancestors membraneEventConsumer membraneEventHistory interactionNetExecution
          interactionNet ml_translator std_prelude

(* The candidate comes from the source page. The registered and queued
   route words can disagree when the recipient rewired in the meantime.
   The grant bit is read by the receiving graph at dispatch. *)
Theorem me_next_worker_decision:
  me_slice events (me_floor start prior) head = (n,x)::xs ==>
  AppReturns (LIST_TYPE NUM
      [1;1;p;s;k;epoch;birth;p';s';k';epoch';birth';
       if permit then 1 else 0;case prior of NONE => 0 | SOME a => SUC a;n;1])
    inet_wire_v (LIST_TYPE NUM
      [if permit /\ IRoute p s k epoch birth = IRoute p' s' k' epoch' birth'
       then 2 else 0])
Proof
  strip_tac >> imp_res_tac me_next_fresh >>
  qmatch_goalsub_abbrev_tac `AppReturns (LIST_TYPE NUM words)` >>
  qmatch_goalsub_abbrev_tac `AppReturns _ _ (LIST_TYPE NUM answer)` >>
  `inet_wire words = answer` suffices_by metis_tac[inet_wire_returns] >>
  unabbrev_all_tac >> Cases_on `prior` >> Cases_on `permit` >>
  simp[inet_wire_def,iplan_def] >> rw[] >> gvs[]
QED
