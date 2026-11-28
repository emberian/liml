Theory framedFutureExecution
Ancestors framedFuture framedFutureObservation replyProtocolExecution
          holeFutureWords fieldRegraftArchive fieldRegraftFlight fieldRegraftService
          replyProtocolService holeFutureWire requestMoveExecution vatTranslation vatWire
          list option pred_set

Theorem translated_ff_words:
  AppReturns (LIST_TYPE NUM (38::input)) vat_wire_v (LIST_TYPE NUM out) <=>
    ff_wire input = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem translated_ff_packet =
  REWRITE_RULE [GSYM translated_ff_words] ff_packet_decodes

Theorem translated_ff_arbitrary_bytes =
  REWRITE_RULE [GSYM translated_ff_words] ff_wire_exact

(* The first worker call accepts a forecast bound to a particular flight.
   Each future call operates the ordinary field service. The complete
   reply, including an open residual archive, is determined at that cut. *)
Theorem translated_ff_prediction =
  REWRITE_RULE [GSYM translated_ff_words,GSYM translated_reply_words] ff_prediction_at_pin

(* The verdict also states what another resident can observe in the actual
   returned words, after both receipts and the opaque continuation are
   accounted for. Different private residual archives can share a head. *)
Definition ff_machine_head_def:
  ff_machine_head r base gift slots w frame screen <=>
    ?out. AppReturns (LIST_TYPE NUM
      (32::rp_packet (gift ++ base) (MAP (rc_eval (rq_env w)) slots) frame))
      vat_wire_v (LIST_TYPE NUM out) /\ ff_observe r out = SOME screen
End

Theorem ff_machine_head_exact:
  ff_machine_head r base gift slots w frame screen <=>
    ff_future_head r base gift slots w frame = SOME screen
Proof simp[ff_machine_head_def,ff_future_head_def,translated_reply_words]
QED

Theorem translated_ff_separator:
  frg_issued flight /\
  AppReturns (LIST_TYPE NUM (38::hfw_packet base
      (ff_archive 0 n slots proof (rp_archive a past p flight)))) vat_wire_v (LIST_TYPE NUM [1]) ==>
  ?r left right gift ls rs.
    proof = hfw_negative left right gift ls rs /\ LENGTH left = n /\ LENGTH right = n /\
    let frame = rp_archive a past p flight in
      ff_machine_head r base gift slots left frame ls /\
      ff_machine_head r base gift slots right frame rs /\ ls <> rs /\
      !other x y. ff_machine_head r base other slots left frame x /\
                  ff_machine_head r base other slots right frame y /\ x <> y ==>
                  set gift SUBSET set other
Proof
  strip_tac >>
  `ff_serve base 0 n slots proof a past p flight = [1]`
    by metis_tac[translated_ff_words,ff_packet_decodes] >>
  drule (iffLR ff_acceptance) >> strip_tac >>
  drule_all ff_least_separating_donation >> strip_tac >>
  qexistsl_tac [`r`,`left`,`right`,`gift`,`ls`,`rs`] >>
  gvs[LET_THM,ff_machine_head_exact] >> metis_tac[SOME_11]
QED
