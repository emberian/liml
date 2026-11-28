Theory interactionFieldIngressTicket
Ancestors framedAdaptive framedFuture framedFutureObservation fieldRegraftFlight
  replyAdaptive replyProtocolService replyProtocolWords replyProtocolObservation
  holeFutureWords fieldJournal dependentFrame list pair option pred_set

Definition ift_poll_def:
  ift_poll fs a past p flight = rp_resume fs [] a past p flight
End
Definition ift_is_wait_def:
  ift_is_wait ([]:num list) = F /\ ift_is_wait (tag::words) = (tag = 8)
End
Definition ift_commits_def:
  ift_commits words <=> fj_success words
End
Definition ift_ticket_def:
  ift_ticket r addr a past p flight = 8 :: (r ++ hfw_address addr ++ rp_archive a past p flight)
End

Theorem ift_resume_render:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  rp_resume fs xs a past p flight =
    ff_render a (past ++ xs) p flight r (rpo_at fs (rpo_describe G env p (past ++ xs)))
Proof simp[GSYM rp_packet_decodes] >> metis_tac[ffa_wire_render,rpa_pin_def]
QED

Triviality ift_render_injective:
  ff_render a xs p flight r left = ff_render a xs p flight r right <=> left = right
Proof metis_tac[ff_observe_render,SOME_11]
QED

Triviality ift_render_wait:
  ff_render a ys p flight r (RPOOpen (RPOField addr)) = ift_ticket r addr a ys p flight
Proof simp[ff_render_def,ift_ticket_def]
QED

Theorem ift_resume_wait_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (rp_resume fs xs a past p flight = ift_ticket r addr a (past ++ xs) p flight <=>
   rpo_at fs (rpo_describe G env p (past ++ xs)) = RPOOpen (RPOField addr))
Proof
  metis_tac[ift_resume_render,ift_render_injective,ift_render_wait]
QED

Theorem ift_resume_result_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (rp_resume fs xs a past p flight = 9::(r ++ hfw_address addr ++ [v]) <=>
   rpo_at fs (rpo_describe G env p (past ++ xs)) = RPOOpen (RPOResult addr v))
Proof
  metis_tac[ift_resume_render,ift_render_injective,List.last (CONJUNCTS ff_render_def)]
QED

Theorem ift_poll_wait_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ift_poll fs a past p flight = ift_ticket r addr a past p flight <=>
   rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField addr))
Proof simp[ift_poll_def] >> metis_tac[APPEND_NIL,ift_resume_wait_exact]
QED

Theorem ift_poll_result_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ift_poll fs a past p flight = 9::(r ++ hfw_address addr ++ [v]) <=>
   rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOResult addr v))
Proof simp[ift_poll_def] >> metis_tac[APPEND_NIL,ift_resume_result_exact]
QED

Triviality ift_render_tags:
  (ift_is_wait (ff_render a past p flight r s) <=> ?addr. s = RPOOpen (RPOField addr)) /\
  (ift_commits (ff_render a past p flight r s) <=> ?e. s = RPOOpen e)
Proof
  Cases_on `s` >> simp[ift_commits_def,fj_success_def,ift_is_wait_def,ff_render_def,df_facts_report_def] >>
  rename1 `RPOOpen e` >> Cases_on `e` >> simp[ff_render_def,ift_commits_def,fj_success_def,ift_is_wait_def]
QED

Theorem ift_commits_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ift_commits (rp_resume fs xs a past p flight) <=>
    ?event. rpo_at fs (rpo_describe G env p (past ++ xs)) = RPOOpen event)
Proof metis_tac[ift_resume_render,ift_render_tags]
QED

Theorem ift_is_wait_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ift_is_wait (ift_poll fs a past p flight) <=>
    ?addr. rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField addr))
Proof simp[ift_poll_def] >> metis_tac[ift_resume_render,APPEND_NIL,ift_render_tags]
QED

(* The length prefix frames history, and the resident bytecode parser frames
   its own code. The remaining words consequently identify the whole flight. *)
Triviality ift_split:
  !u v x y:num list. LENGTH u = LENGTH v ==>
    (u ++ x = v ++ y <=> u = v /\ x = y)
Proof
  Induct >> Cases_on `v` >> simp[] >> metis_tac[]
QED

Triviality ift_code_prefix:
  rp_encode p ++ flight = rp_encode q ++ journey <=> p = q /\ flight = journey
Proof eq_tac >- (disch_then (mp_tac o AP_TERM ``rp_parse``) >> simp[]) >> rw[]
QED

Theorem ift_archive_injective:
  rp_archive a past p flight = rp_archive b ys q journey <=>
    a = b /\ past = ys /\ p = q /\ flight = journey
Proof
  pure_rewrite_tac[rp_archive_def,CONS_11,GSYM APPEND_ASSOC] >>
  reverse eq_tac >- (strip_tac >> gvs[]) >>
  strip_tac >> drule (Q.SPECL [`past`,`ys`,`rp_encode p ++ flight`,`rp_encode q ++ journey`] ift_split) >>
  disch_then (fn th => drule (iffLR th)) >> simp[ift_code_prefix]
QED

Triviality ift_address_prefix:
  hfw_address addr ++ tail = hfw_address addr' ++ tail' <=> addr = addr' /\ tail = tail'
Proof
  Cases_on `addr` >> TRY (PairCases_on `x`) >> Cases_on `addr'` >>
  TRY (PairCases_on `x`) >> simp[hfw_address_def,CONJ_ASSOC]
QED

Theorem ift_ticket_injective:
  LENGTH r = LENGTH s ==>
  (ift_ticket r addr a past p flight = ift_ticket s addr' b ys q journey <=>
    r = s /\ addr = addr' /\ a = b /\ past = ys /\ p = q /\ flight = journey)
Proof
  strip_tac >> simp[ift_ticket_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
     ift_split,ift_address_prefix,ift_archive_injective]
QED

(* A quoted ticket can come from another vat. The receiving poll determines
   every field of the quote, including the past, independently of how it was
   obtained. Issued flight receipts always have the same framed length. *)
Theorem ift_poll_quoted:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  LENGTH r = LENGTH s ==>
  (ift_poll fs a past p flight = ift_ticket s addr b ys q journey <=>
    r = s /\ a = b /\ past = ys /\ p = q /\ flight = journey /\
    rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField addr))
Proof
  strip_tac >> reverse eq_tac
  >- (strip_tac >> gvs[] >> metis_tac[ift_poll_wait_exact]) >>
  strip_tac >>
  `ift_is_wait (ift_poll fs a past p flight)` by simp[ift_ticket_def,ift_is_wait_def] >>
  `?d. rpo_at fs (rpo_describe G env p past) = RPOOpen (RPOField d)`
     by metis_tac[ift_is_wait_exact] >>
  `ift_ticket r d a past p flight = ift_ticket s addr b ys q journey`
     by metis_tac[ift_poll_wait_exact] >>
  qpat_x_assum `ift_ticket _ _ _ _ _ _ = ift_ticket _ _ _ _ _ _` mp_tac >>
  simp[ift_ticket_injective] >> metis_tac[]
QED

Theorem ift_flight_receipt_length:
  frg_flight flight a = SOME (G,env,origin,r,need) ==> LENGTH r = 10
Proof simp[frg_flight_exact] >> rw[] >> simp[]
QED
