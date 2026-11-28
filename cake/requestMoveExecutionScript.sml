Theory requestMoveExecution
Ancestors
  vatTranslation vatWire ml_translator requestConversionCanonical requestKeyNormal
  requestTicketMoveLaws requestTicketComposition

(* An actual CakeML return determines its abstract natural list uniquely.
   Compare both specifications on the same input value and initial heap. *)
Triviality worker_postconditions_overlap:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Triviality worker_numlist_injective:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

val worker_input_rep = MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)
  |> REWRITE_RULE [IsTypeRep_def];

Theorem worker_returns_exact:
  AppReturns (LIST_TYPE NUM ws) vat_wire_v (LIST_TYPE NUM out) <=> vat_wire ws = out
Proof
  `AppReturns (LIST_TYPE NUM ws) vat_wire_v (LIST_TYPE NUM (vat_wire ws))`
    by simp[BETA_RULE (REWRITE_RULE [Arrow_def] worker_certificate)] >>
  reverse eq_tac >- (strip_tac >> gvs[]) >> strip_tac >>
  `?u. LIST_TYPE NUM out u /\ LIST_TYPE NUM (vat_wire ws) u`
    by metis_tac[worker_postconditions_overlap,worker_input_rep] >>
  metis_tac[worker_numlist_injective]
QED

Theorem translated_request_move:
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre post l r w a body B)) vat_wire_v
    (LIST_TYPE NUM (rq_move fs vs s pre post l r w a body B))
Proof simp[worker_returns_exact,wire_request_move]
QED

Theorem translated_request_move_malformed:
  rq_parse ws = NONE ==> AppReturns (LIST_TYPE NUM (22::ws)) vat_wire_v (LIST_TYPE NUM [2])
Proof simp[worker_returns_exact,wire_request_move_malformed]
QED

(* The payload shows the old warrant pushed to the destination, the actual
   reply pulled back to the source and the result returned by the saved body.
   Quantification over ws includes words never produced by our encoder. *)
Theorem translated_move_observation_exact:
  AppReturns (LIST_TYPE NUM (22::ws)) vat_wire_v (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) <=>
  ?fs vs s pre post l r body B.
    ws = rq_packet fs vs s pre post l r w0 a1 body B /\
    cv_decide fs (MAP (K RNat) vs) l RNat /\ cv_decide fs (MAP (K RNat) vs) r RNat /\
    rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\ k = rc_eval (rq_env vs) l /\
    src = rq_port s pre /\ dst = rq_port s (pre ++ post) /\ c = rq_clock_code (pre ++ post) /\
    w1 = rq_ticket_move post w0 /\ a0 = rq_ticket_move post a1 /\
    rq_supported fs src k w0 a0 /\ rq_supported fs dst k w1 a1 /\
    cv_decide fs (rq_context l vs) body B /\ v = rc_eval (rq_env (a0::w0::c::src::vs)) body
Proof
  simp[worker_returns_exact,vat_wire_def,rq_wire_exact,rq_move_success] >>
  metis_tac[rq_formed_nf_complete]
QED

Theorem translated_move_typed_receipt:
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre post l r w a body B)) vat_wire_v
    (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) ==>
  rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
  rq_callback_back post (rq_open_callback vs src body) w1 a1 c = v
Proof
  simp[worker_returns_exact,wire_request_move] >>
  metis_tac[rq_move_typed_receipt,rq_pulled_callback_returns]
QED

Theorem translated_move_refuses_stale_reply:
  ~MEM (target,statement,rq_ticket_move post a) fs ==>
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre post l r w a
              (RVar 0) (RGround (RLit target) (RLit statement)))) vat_wire_v (LIST_TYPE NUM [0])
Proof
  simp[worker_returns_exact,wire_request_move,rq_move_refuses_stale_reply_retag]
QED

Theorem translated_request_move_composes:
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre left l m w a1 b0 B0)) vat_wire_v
    (LIST_TYPE NUM [1;k;p0;p1;c1;w;w1;a0;a1;v0]) /\
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s (pre ++ left) right m r w1 a b1 B1)) vat_wire_v
    (LIST_TYPE NUM [1;k;p1;p2;c2;w1;w2;a1;a;v1]) ==>
  AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre (left ++ right) l r w a b0 B0)) vat_wire_v
    (LIST_TYPE NUM [1;k;p0;p2;c2;w;w2;a0;a;rq_open_callback vs p0 b0 w a0 c2])
Proof
  simp[worker_returns_exact,wire_request_move] >> metis_tac[rq_checked_move_composes]
QED
