Theory circleTransportQueryReceipt
Ancestors circleTransportQueryRegrade circleTransportOpenQuery circleTransportReadback
          circleTransportExecution circleTransportWire circleTransportCodec circleTransportCut
          circleTransportObservation circleTransport observationJointDialogue
          requestMoveExecution ml_translator vatTranslation vatWire integer list rich_list
Libs Cooper

(* The streaming state is one ticket in the native ABI. Updating it takes
   the receiver's new leg backwards and the source's new leg forwards. *)
Definition ctqr_update_def:
  ctqr_update old fresh gap path = ctr_read old fresh path gap
End

Definition ctqr_restore_def:
  ctqr_restore gap incoming = ct_act F [gap] incoming
End

Theorem ctqr_update_value:
  ct_value (ctqr_update old fresh gap path) = ct_value gap + ctg_delta old fresh path
Proof
  simp[ctqr_update_def,ctr_read_def,ct_act_value,ctg_delta_def,cto_delta_def,
       ct_degree_reverse,ct_neg_value] >> Cases_on `old` >> Cases_on `fresh` >>
  simp[] >> Cooper.COOPER_TAC
QED

Theorem ctqr_restore_value:
  ct_value (ctqr_restore gap incoming) = ct_value incoming + ct_value gap
Proof simp[ctqr_restore_def,ct_act_value,ct_degree_def,ct_add_value,ct_value_def]
QED

Theorem ctqr_receipt_step:
  ct_value gap = ctg_gap old fresh past ==>
  ct_value (ctqr_update old fresh gap p) = ctg_gap old fresh (past ++ [(p,r)]) /\
  ctqr_restore (ctqr_update old fresh gap p) (ct_act fresh p (ctq_cut fresh start past)) =
    ct_act old p (ctq_cut old start past)
Proof
  simp[ctqr_update_value,ctg_gap_snoc] >> strip_tac >>
  pure_once_rewrite_tac[GSYM ct_value_injective] >>
  simp[ctqr_update_value,ctqr_restore_value] >> metis_tac[ctg_source_value]
QED

(* All four circle requests are calls to the existing translated worker.
   No branch, full prefix replay or new opcode is required at this step. *)
Theorem ctqr_worker_step:
  let inv = ct_reverse p; pre = ct_act fresh inv gap;
      next = ctqr_update old fresh gap p
  in ctr_returns (CTWInverse p) (1::ct_put_path inv) /\
     ctr_returns (CTWApply (fresh,gap,inv)) (1::ct_put_int pre) /\
     ctr_returns (CTWApply (old,pre,p)) (1::ct_put_int next) /\
     ctr_returns (CTWApply (F,incoming,[next])) (1::ct_put_int (ctqr_restore next incoming))
Proof simp[LET_THM,ctqr_update_def,ctqr_restore_def,ctr_read_def,
           GSYM ctw_run_def,ctr_request_returns]
QED

(* The next callback body and the evidence cut under which it is judged
   may depend on every previous reply and on the new question. *)
Definition ctqr_answer_def:
  ctqr_answer old start facts bodies past p =
    vat_wire (ctr_observer_packet (facts past p) (bodies past p)
      (ct_act old p (ctq_cut old start past)))
End

Definition ctqr_packet_def:
  ctqr_packet old fresh gap start facts bodies past p =
    ctr_observer_packet (facts past p) (bodies past p)
      (ctqr_restore (ctqr_update old fresh gap p) (ct_act fresh p (ctq_cut fresh start past)))
End

Theorem ctqr_exact_callback:
  ct_value gap = ctg_gap old fresh past ==>
  (AppReturns (LIST_TYPE NUM (ctqr_packet old fresh gap start facts bodies past p))
              vat_wire_v (LIST_TYPE NUM out) <=>
   ctqr_answer old start facts bodies past p = out)
Proof simp[ctqr_packet_def,ctqr_answer_def,worker_returns_exact,ctqr_receipt_step]
QED

(* Receipt computations can run incrementally, from zero or any saved
   cut. The HOL fold is the invariant witness for an arbitrary history. *)
Definition ctqr_receipt_def:
  ctqr_receipt old fresh past =
    FOLDL (λgap e. ctqr_update old fresh gap (FST e)) (CPos 0) past
End

Theorem ctqr_receipt_correct:
  !past. ct_value (ctqr_receipt old fresh past) = ctg_gap old fresh past
Proof
  Induct using SNOC_INDUCT >- simp[ctqr_receipt_def,ctg_gap_def,ct_value_def] >>
  Cases >> simp[SNOC_APPEND,ctqr_receipt_def,FOLDL_APPEND,ctqr_update_value,ctg_gap_snoc] >>
  fs[ctqr_receipt_def]
QED

Theorem ctqr_open_callbacks:
  ojd_play asks menu (λpast p. vat_wire (ctqr_packet old fresh (ctqr_receipt old fresh past)
     start facts bodies past p)) finish journal =
  ojd_play asks menu (ctqr_answer old start facts bodies) finish journal
Proof
  `(λpast p. vat_wire (ctqr_packet old fresh (ctqr_receipt old fresh past)
       start facts bodies past p)) = ctqr_answer old start facts bodies`
    by simp[FUN_EQ_THM,ctqr_packet_def,ctqr_answer_def,ctqr_receipt_step,ctqr_receipt_correct] >>
  simp[]
QED
