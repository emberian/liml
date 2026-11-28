Theory conversionScriptClock
Ancestors
  conversionScriptExecution conversionScriptWire conversionScriptPacket
  conversionScriptFrame conversionScriptRefinement conversionScriptMap conversionSourceCode
  conversionSourceFrame conversionSource

(* One source crosses both vats. The second issue selects the historical
   capture. The two guards inspect the first and the second emitted clocks. *)
Definition csk_issue_def:
  csk_issue swap = cst_action (SDFIssue (sdf_birth swap))
End

Definition csk_choose_def:
  csk_choose =
    CSIf (CSPast 0) 4 2
      (CSIf CSNow 4 3 (CSDo CSNow (SDFReturn 21)) (CSDo CSNow (SDFReturn 30))) CSId
End

Definition csk_source_def:
  csk_source swap =
    CSSeq (CSDo CSNow (SDFCapture 1))
     (CSSeq (CSDo CSNow (SDFIssue (sdf_birth F)))
      (CSSeq (CSDo (CSPast 0) (SDFIssue (sdf_birth swap))) csk_choose))
End

Definition csk_code_def:
  csk_code swap = csc_compile (csm_program cst_action (csk_source swap))
End

Definition csk_choose_code_def:
  csk_choose_code = csc_compile (csm_program cst_action csk_choose)
End

Definition csk_open_def:
  csk_open = cst_image sdf_lexical SDFOpen
End

Definition csk_captured_def:
  csk_captured = cst_image sdf_lexical (SDFCaptured 1 [0])
End

Definition csk_flight_def:
  csk_flight swap =
    let q = sdf_grow (sdf_birth swap) sdf_lexical;
        offer = if swap then [7;0;1;3;12;13] else [7;0;0;2;12;12]
    in cst_image (q with sdf_reply := 0) (SDFIssued 1 (0::offer))
End

Definition csk_receipt_def:
  csk_receipt swap =
    if swap then [1n;7;0;1;3;12;13;20;21;20] else [1;7;0;0;2;12;12;30;30;30]
End

Definition csk_actual_def:
  csk_actual swap = cst_action (SDFReturn (if swap then 21 else 30))
End

Definition csk_return_pc_def:
  csk_return_pc swap = if swap then 5n else 7
End

Definition csk_initial_def:
  csk_initial fuel =
    <| cs_history := [csk_open];
       cs_path := ([] : (cs_phase # num list # num list # num list) list);
       cs_fuel := fuel |>
End

Definition csk_record_def:
  csk_record ph op origin next st =
    st with <| cs_history := next :: st.cs_history;
               cs_path := (ph,op,origin,next) :: st.cs_path; cs_fuel := 0 |>
End

Definition csk_sender_def:
  csk_sender =
    let captured = csk_record CSNow (cst_action (SDFCapture 1))
                     csk_open csk_captured (csk_initial 2)
    in csk_record CSNow (csk_issue F) csk_captured (csk_flight F) captured
End

Definition csk_receiver_def:
  csk_receiver swap =
    csk_record (CSPast 0) (csk_issue swap) csk_captured (csk_flight swap) csk_sender
End

Definition csk_finished_def:
  csk_finished swap = csk_record CSNow (csk_actual swap) (csk_flight swap)
    (csk_receipt swap) (csk_receiver swap)
End

Theorem csk_clock_fields:
  !swap. csw_read (csk_flight swap) 4 = SOME (if swap then 3 else 2)
Proof Cases >> EVAL_TAC
QED

Definition csk_departure_def:
  csk_departure swap =
    csw_reply (CSPaused (CSPast 0) (csk_issue swap)) 2 (csk_code swap) csk_sender
End

Definition csk_waiting_def:
  csk_waiting swap = csw_reply (CSPaused CSNow (csk_actual swap))
    (csk_return_pc swap) (csk_code swap) (csk_receiver swap)
End

Definition csk_denied_def:
  csk_denied = csw_reply (CSRefused CSNow (csk_actual T) [6;1;1;7;13])
    (csk_return_pc T) (csk_code T) (csk_receiver T)
End

Definition csk_done_def:
  csk_done swap = csw_reply (CSOK : (num list,num list) cs_status)
    9 (csk_code swap) (csk_finished swap)
End

(* Receiver calls reuse the previous worker's checkpoint bytes. The caller
   supplies just the new fuel and its local authority table. *)
Definition csk_receive_def:
  csk_receive fs fuel previous next <=>
    ?packet. csw_resubmit fs fuel previous = SOME packet /\
      AppReturns (LIST_TYPE NUM (33::packet)) vat_wire_v (LIST_TYPE NUM next)
End

Theorem translated_csk_departure:
  !swap. AppReturns (LIST_TYPE NUM (33::csw_packet sdf_grants 0
    (csk_code swap) (csk_initial 2))) vat_wire_v (LIST_TYPE NUM (csk_departure swap))
Proof
  Cases >> simp[translated_csw_words,csw_wire_def] >> EVAL_TAC
QED

(* Starting with the sender's actual bytes, the receiver addresses the past
   capture and parks on the return selected by the two observed clock words. *)
Theorem translated_csk_branch:
  !swap. csk_receive sdf_grants 1 (csk_departure swap) (csk_waiting swap) /\
         csk_receive sdf_grants 1 (csk_waiting swap) (csk_done swap)
Proof
  Cases >> simp[csk_receive_def,csk_departure_def,csk_waiting_def,translated_csw_words,
                csw_wire_def] >> EVAL_TAC
QED

(* The very same compiled suffix can be loaded over either received history.
   Its two observations determine the incoming ticket and callback value. *)
Theorem translated_csk_same_code:
  !swap. AppReturns (LIST_TYPE NUM (33::csw_packet sdf_grants 0
      csk_choose_code (csk_receiver swap with cs_fuel := 1)))
    vat_wire_v (LIST_TYPE NUM (csw_reply (CSOK : (num list,num list) cs_status)
      (LENGTH csk_choose_code) csk_choose_code (csk_finished swap)))
Proof Cases >> simp[translated_csw_words,csw_wire_def] >> EVAL_TAC
QED

(* Withdrawing the destination warrant after issue consumes the attempted
   return. The archived PC, both offer clocks, and all three events survive.
   The next call consumes those returned bytes and settles the original reply. *)
Theorem translated_csk_retry:
  csk_receive (FILTER (λf. f <> (1,7,13)) sdf_grants) 1 (csk_waiting T) csk_denied /\
  csk_receive sdf_grants 1 csk_denied (csk_done T)
Proof
  simp[csk_receive_def,csk_waiting_def,csk_denied_def,translated_csw_words,
       csw_wire_def] >> EVAL_TAC
QED
