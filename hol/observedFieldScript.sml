Theory observedField
Ancestors
  openImage openClockObservation runCallback replyProtocol residentCalculus
  residentChecker requestTransport list alist option pair pred_set

(* The source reports a particular terminal and supplies its complete logical
   tape. Historical grant checking happens inside oi_run. *)
Definition of_origin_def:
  of_origin code entry history historical grants ev =
    let replay = oi_run code code entry history historical grants 0 in
    if SND replay = history /\ rcb_observe (FST replay) = SOME ev
    then SOME (rcb_value ev) else NONE
End

(* A published callback and a supplied field use the same terminal observation. *)
Theorem of_callback_origin:
  rcb_replay code entry history historical grants ev arms = SOME (word,body) <=>
  of_origin code entry history historical grants ev = SOME (rcb_value ev) /\
  ALL_DISTINCT (MAP FST arms) /\ ALOOKUP arms (rcb_value ev) = SOME body /\ word = oco_word history
Proof
  Cases_on `oi_run code code entry history historical grants 0` >>
  simp[rcb_replay_exact,of_origin_def,LET_THM] >> rw[] >> gvs[] >> metis_tac[]
QED

(* The partial source observation supplies one field between an already read
   prefix and an arbitrary continuation. Reopening checks the old prefix
   demands, the new address computation, then membership at that address.
   In particular the donor can replay successfully while this read refuses. *)
Theorem of_ground_receive:
  of_origin code entry history historical grants ev = SOME v /\
  rp_walk st past = SOME ((p,vs),ds) /\
  rp_peek p vs = (RPField (RGround r k) next,es) ==>
  OPTION_BIND (of_origin code entry history historical grants ev)
    (λx. rp_receive (rc_admits live) st (past ++ (x::rest))) =
    if set ds SUBSET set live /\ set es SUBSET set live /\
       MEM (rc_eval (rq_env vs) r,rc_eval (rq_env vs) k,v) live
    then rp_receive (rc_admits live) (next,v::vs) rest
    else NONE
Proof
  strip_tac >>
  `rp_receive (rc_admits live) st (past ++ (v::rest)) =
     if set ds SUBSET set live then rp_receive (rc_admits live) (p,vs) (v::rest) else NONE`
    by metis_tac[rp_resume_at_cut] >>
  simp[rp_receive_def,rp_step_live,rp_step_def] >> rw[] >> gvs[]
QED

Theorem of_ground_admission_iff:
  of_origin code entry history historical grants ev = SOME v /\
  rp_walk st past = SOME ((p,vs),ds) /\
  rp_peek p vs = (RPField (RGround r k) next,es) ==>
  (rp_receive (rc_admits live) st (past ++ [v]) = SOME (next,v::vs) <=>
   set ds SUBSET set live /\ set es SUBSET set live /\
   MEM (rc_eval (rq_env vs) r,rc_eval (rq_env vs) k,v) live)
Proof
  strip_tac >>
  mp_tac (Q.INST [`rest` |-> `[]:num list`] of_ground_receive) >>
  simp[rp_receive_def] >> rw[] >> gvs[]
QED
