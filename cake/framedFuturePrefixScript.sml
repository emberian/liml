Theory framedFuturePrefix
Ancestors framedFutureObservation framedFuture fieldRegraftFlight replyProtocolService
          replyProtocolObservation replyProtocolCut replyProtocol residentCalculus
          list pair option pred_set

Triviality ffp_receive_append:
  !xs st ys. rp_receive J st (xs ++ ys) =
    case rp_receive J st xs of NONE => NONE | SOME mid => rp_receive J mid ys
Proof
  Induct >> simp[rp_receive_def] >> rpt gen_tac >> Cases_on `rp_take J st h` >> simp[]
QED

Triviality ffp_live_before_input:
  rp_receive J (p,env) (prefix ++ y::ys) = SOME last ==>
  ?q ws A next. rp_receive J (p,env) prefix = SOME (q,ws) /\
    rp_live J q ws = SOME (RPField A next) /\ rc_sem_type J (rq_env ws) A y
Proof
  simp[ffp_receive_append,AllCaseEqs()] >> strip_tac >>
  PairCases_on `mid` >> fs[rp_receive_def,rp_take_def,AllCaseEqs()] >> metis_tac[]
QED

(* Successful preflight consumes the next value at its actual field type.
   The shorter inspection recovers that type in the prefix environment. *)
Theorem ffp_inspect_prefix:
  rpo_screen history (rp_inspect G env p (prefix ++ y::ys) fs) = RPOOpen e ==>
  ?A ws q next. rp_inspect G env p prefix fs = RPWait A /\
    rp_receive (rc_admits fs) (p,env) prefix = SOME (q,ws) /\
    rp_live (rc_admits fs) q ws = SOME (RPField A next) /\
    rc_sem_type (rc_admits fs) (rq_env ws) A y
Proof
  Cases_on `rp_inspect G env p (prefix ++ y::ys) fs` >> simp[] >> strip_tac >>
  fs[rp_wait_exact,rp_yield_exact] >> metis_tac[ffp_live_before_input]
QED

Theorem ffp_wire_render:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  rp_wire (rp_packet fs extra (rp_archive a past p flight)) =
    ff_render a (past ++ extra) p flight r
      (rpo_screen (REVERSE (past ++ extra) ++ env) (rp_inspect G env p (past ++ extra) fs))
Proof strip_tac >> pure_rewrite_tac[rp_packet_decodes] >> metis_tac[frg_resume_funded,ff_render_exact]
QED

(* A proper commit can only ask for the next field, carrying the residual
   for the consumed prefix and the same receipt as the complete preflight. *)
Theorem ffp_wire_prefix:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  ff_observe r (rp_wire (rp_packet fs (prefix ++ y::ys) (rp_archive a past p flight))) =
     SOME (RPOOpen e) ==>
  ?address. rp_wire (rp_packet fs prefix (rp_archive a past p flight)) =
    8::(r ++ hfw_address address ++ rp_archive a (past ++ prefix) p flight)
Proof
  strip_tac >> drule_all ffp_wire_render >> strip_tac >> fs[ff_observe_render,APPEND_ASSOC] >>
  drule ffp_inspect_prefix >> strip_tac >> simp[ff_render_def] >> metis_tac[]
QED

(* The full trial and the remaining fields from the returned checkpoint
   agree even on a later cut, whenever the issued flight is funded there. *)
Theorem ffp_wire_split:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  rp_wire (rp_packet fs rest (rp_archive a (past ++ prefix) p flight)) =
  rp_wire (rp_packet fs (prefix ++ rest) (rp_archive a past p flight))
Proof strip_tac >> pure_rewrite_tac[rp_packet_decodes] >> metis_tac[frg_resume_funded,APPEND_ASSOC]
QED

(* One submitted field consumes one input. If the projection contained more
   inputs, the untouched tail can reproduce the trial at the returned pin. *)
Theorem ffp_commit_head:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  ff_observe r (rp_wire (rp_packet fs (x::rest) (rp_archive a past p flight))) =
     SOME (RPOOpen e) ==>
  let pin = rp_archive a past p flight;
      next = rp_archive a (past ++ [x]) p flight
  in if NULL rest then rp_wire (rp_packet fs [x] pin) = rp_wire (rp_packet fs (x::rest) pin)
     else (?address. rp_wire (rp_packet fs [x] pin) = 8::(r ++ hfw_address address ++ next)) /\
          rp_wire (rp_packet fs rest next) = rp_wire (rp_packet fs (x::rest) pin)
Proof
  Cases_on `rest` >> simp[LET_THM] >> strip_tac >>
  conj_tac >> metis_tac[CONJUNCT1 APPEND,CONJUNCT2 APPEND,ffp_wire_prefix,ffp_wire_split]
QED
