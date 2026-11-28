Theory replyExperimentExample
Ancestors
  replyExperimentMachine fieldCheckpointMergeExample fieldRegraftService fieldRegraftWords fieldHandoffExample
  replyProtocolService replyProtocolObservation framedFutureObservation framedAdaptive replyAdaptive
  dependentCoordinateProgram dependentFrame dependentFrameWords dependentFrameWire
  requestTransport residentCalculus requestMoveExecution vatWire vatTranslation list

(* The first archived field is reconstructed from the new receipt's clock.
   A common natural-valued send determines the address of the final field.
   The translated worker returns that field's witness at its dependent type. *)
Definition remx_ground_def:
  remx_ground n = RGround (RVar (n+2)) (RAdd (RVar n) (RVar (n+1)))
End

Definition remx_receiver_def:
  remx_receiver = RPRead RNat (RPRead RNat (RPRead (remx_ground 0)
                   (RPReturn (remx_ground 1) (RVar 0))))
End

Definition remx_route_def:
  remx_route b = if b then [F;F;F] else [F;F]
End

Definition remx_clock_def:
  remx_clock b = if b then 8n else 4n
End

Definition remx_archive_def:
  remx_archive b xs = rp_archive 200 (remx_clock b :: xs) remx_receiver (fcm_flight (remx_route b))
End

Definition remx_open_def:
  remx_open b = 8 :: (fcm_receipt (remx_clock b) ++ [0] ++ remx_archive b [])
End

Definition remx_address_def:
  remx_address b x = (remx_clock b,x+remx_clock b)
End

Definition remx_wait_def:
  remx_wait b x = 8 :: (fcm_receipt (remx_clock b) ++ [1;remx_clock b;x+remx_clock b] ++ remx_archive b [x])
End

Definition remx_yield_def:
  remx_yield b x w = 9 :: (fcm_receipt (remx_clock b) ++ [1;remx_clock b;x+remx_clock b;w])
End

Definition remx_regraft_def:
  remx_regraft b = frg_packet fcm_base fcm_base (DCPField 2 4)
     200 [5] remx_receiver (fcm_flight []) 200 remx_receiver (fcm_flight (remx_route b))
End

Triviality remx_worker:
  AppReturns (LIST_TYPE NUM (32::ws)) vat_wire_v (LIST_TYPE NUM out) <=> rp_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem remx_regraft_both:
  AppReturns (LIST_TYPE NUM (36 :: remx_regraft b)) vat_wire_v
    (LIST_TYPE NUM (frg_success [remx_clock b] (remx_open b)))
Proof Cases_on `b` >> simp[worker_returns_exact,vat_wire_def] >> EVAL_TAC
QED

Theorem remx_before_send:
  rp_wire (rp_packet (gift ++ fcm_base) [] (remx_archive b [])) = remx_open b
Proof
  Cases_on `b` >>
  simp[remx_archive_def,remx_route_def,remx_clock_def,rp_packet_decodes,rp_resume_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> simp[MEM_APPEND]
QED

Theorem remx_after_send:
  rp_wire (rp_packet (gift ++ fcm_base) [x] (remx_archive b [])) = remx_wait b x
Proof
  Cases_on `b` >>
  simp[remx_archive_def,remx_route_def,remx_clock_def,rp_packet_decodes,rp_resume_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> simp[MEM_APPEND]
QED

Theorem remx_after_reply:
  rp_wire (rp_packet (gift ++ fcm_base) [w] (remx_archive b [x])) =
    if MEM (remx_clock b,x+remx_clock b,w) gift then remx_yield b x w
    else df_facts_report [(remx_clock b,x+remx_clock b,w)]
Proof
  Cases_on `b` >>
  simp[remx_archive_def,remx_route_def,remx_clock_def,rp_packet_decodes,rp_resume_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> simp[MEM_APPEND] >>
  Cases_on `MEM (8,x+8,w) gift` >> Cases_on `MEM (4,x+4,w) gift` >> gvs[] >> EVAL_TAC
QED

(* Reopening the initial pin with accumulated observations and following the
   smaller archive actually returned by the first send yield the same bytes. *)
Theorem remx_follow_emitted:
  rp_wire (rp_packet fs [x;w] (remx_archive b [])) =
  rp_wire (rp_packet fs [w] (remx_archive b [x]))
Proof simp[remx_archive_def,rp_packet_decodes,rp_resume_def]
QED

Definition remx_repair_def:
  remx_repair (RPOOpen (RPOField (SOME (r,k)))::rest) = RPADonate [(r,k,k)] /\
  remx_repair _ = RPADonate []
End

Definition remx_send_def:
  remx_send (RPOOpen (RPOField (SOME (r,k)))::rest) = RPASend k /\
  remx_send _ = RPASend 0
End

Definition remx_plan_def:
  remx_plan x = [K (RPASend x); remx_repair; remx_send]
End

(* Each stage poses the same question to either vat. The repair reads its
   address from the screen, and the final send reads its value there too. *)
Definition remx_screens_def:
  remx_screens b x =
    [RPOOpen (RPOField NONE);
     RPOOpen (RPOField (SOME (remx_address b x)));
     RPOOpen (RPOField (SOME (remx_address b x)));
     RPOOpen (RPOResult (SOME (remx_address b x)) (x+remx_clock b))]
End

Triviality remx_screen:
  rem_screen r archive (xs,fs) seen <=>
    ff_observe r (rp_wire (rp_packet fs xs archive)) = SOME seen
Proof simp[rem_screen_def,remx_worker]
QED

Triviality remx_natural_head:
  rem_screen (fcm_receipt (remx_clock b)) (remx_archive b []) ([],gift ++ fcm_base) h <=>
    h = RPOOpen (RPOField NONE)
Proof
  simp[remx_screen,remx_before_send,remx_open_def,fcm_receipt_def,ff_observe_def,ff_head_def] >> metis_tac[]
QED

Triviality remx_ground_head:
  rem_screen (fcm_receipt (remx_clock b)) (remx_archive b []) ([x],gift ++ fcm_base) h <=>
    h = RPOOpen (RPOField (SOME (remx_address b x)))
Proof
  simp[remx_screen,remx_after_send,remx_wait_def,remx_address_def,fcm_receipt_def,ff_observe_def,ff_head_def] >> metis_tac[]
QED

Triviality remx_value_head:
  MEM (remx_clock b,x+remx_clock b,w) gift ==>
  (rem_screen (fcm_receipt (remx_clock b)) (remx_archive b []) ([x;w],gift ++ fcm_base) h <=>
    h = RPOOpen (RPOResult (SOME (remx_address b x)) w))
Proof
  simp[remx_screen,remx_follow_emitted,remx_after_reply,remx_yield_def,remx_address_def,fcm_receipt_def,
       ff_observe_def,ff_head_def] >> metis_tac[]
QED

(* Keep the concrete list shape produced by prepending a one-row donation. *)
val remx_ground_prepended =
  SIMP_RULE list_ss [] (Q.INST [`gift` |-> `fact::gift`] remx_ground_head);
val remx_value_prepended =
  SIMP_RULE list_ss [] (Q.INST [`gift` |-> `(remx_clock b,x+remx_clock b,w)::gift`] remx_value_head);

Theorem remx_observed_repair:
  rem_play (fcm_receipt (remx_clock b)) (remx_archive b []) ([],gift ++ fcm_base) []
    (remx_plan x) screens <=> screens = remx_screens b x
Proof
  simp[remx_plan_def,remx_screens_def,rem_play_def,remx_natural_head,remx_ground_head,remx_address_def,
       remx_ground_prepended,remx_value_prepended,remx_repair_def,remx_send_def,rpa_next_def] >>
  metis_tac[]
QED

Theorem remx_crossed_repair:
  AppReturns (LIST_TYPE NUM (32 :: rp_packet
    ([(remx_clock (~b),x+remx_clock (~b),x+remx_clock (~b))] ++ fcm_base)
    [x+remx_clock (~b)] (remx_archive b [x]))) vat_wire_v
    (LIST_TYPE NUM (df_facts_report [(remx_clock b,x+remx_clock b,x+remx_clock (~b))]))
Proof
  pure_rewrite_tac[remx_worker,remx_after_reply] >> Cases_on `b` >> simp[remx_clock_def]
QED

Theorem remx_experiment_distinguishes:
  !x gift. ~(?screens.
    rem_play (fcm_receipt (remx_clock F)) (remx_archive F []) ([],gift ++ fcm_base) [] (remx_plan x) screens /\
    rem_play (fcm_receipt (remx_clock T)) (remx_archive T []) ([],gift ++ fcm_base) [] (remx_plan x) screens)
Proof simp[remx_observed_repair,remx_screens_def,remx_address_def,remx_clock_def]
QED

(* A minimum distinguishing experiment takes exactly one round. This also
   classifies every possible first move, including arbitrary donations. *)
Theorem remx_first_move:
  rem_tape (fcm_receipt (remx_clock b)) (remx_archive b []) ([],gift ++ fcm_base) [move] screens <=>
    screens = [RPOOpen (RPOField NONE);
      case move of RPADonate more => RPOOpen (RPOField NONE)
        | RPASend x => RPOOpen (RPOField (SOME (remx_address b x)))]
Proof
  Cases_on `move` >>
  simp[rem_tape_def,rem_play_def,remx_natural_head,remx_ground_head,rpa_next_def,APPEND_ASSOC]
QED

Theorem remx_shortest_first:
  (?screens.
    rem_tape (fcm_receipt (remx_clock F)) (remx_archive F []) ([],gift ++ fcm_base) [] screens /\
    rem_tape (fcm_receipt (remx_clock T)) (remx_archive T []) ([],gift ++ fcm_base) [] screens) /\
  (!move. (?screens.
    rem_tape (fcm_receipt (remx_clock F)) (remx_archive F []) ([],gift ++ fcm_base) [move] screens /\
    rem_tape (fcm_receipt (remx_clock T)) (remx_archive T []) ([],gift ++ fcm_base) [move] screens) <=>
    ?more. move = RPADonate more)
Proof
  conj_tac >- simp[rem_tape_def,rem_play_def,remx_natural_head] >>
  gen_tac >> Cases_on `move` >> simp[remx_first_move,remx_address_def,remx_clock_def]
QED
