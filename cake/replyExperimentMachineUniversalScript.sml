Theory replyExperimentMachineUniversal
Ancestors replyExperimentMachine replyExperimentMachineSearch replyAdaptiveCuts replyAdaptive list

(* All natural-valued sends are available, including values chosen by the
   observer after opening a previously unknown ground address. *)
Theorem rem_funded_equivalence:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) ==>
  (rac_same (rpa_pin G env p past) ([],fs) (rpa_pin H ws q prior) ([],gs) <=>
   !plan hist screens.
     (rem_play r left ([],fs) hist plan screens <=> rem_play s right ([],gs) hist plan screens))
Proof
  strip_tac >> eq_tac >- metis_tac[rac_strategies,rem_read_play] >>
  simp[rac_adaptive_exact] >> metis_tac[rem_read_play]
QED

Theorem rem_funded_separates:
  rem_read left fs = SOME(G,env,p,past,r) /\ rem_read right gs = SOME(H,ws,q,prior,s) ==>
  (rpa_trace (rpa_pin G env p past) ([],fs) ms <> rpa_trace (rpa_pin H ws q prior) ([],gs) ms <=>
   rem_separates r left fs s right gs ms)
Proof simp[rem_separates_def] >> metis_tac[rem_read_tape]
QED
