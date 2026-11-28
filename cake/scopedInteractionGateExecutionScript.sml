Theory scopedInteractionGateExecution
Ancestors scopedInteractionGate scopedFamilyExecution scopedOperationExecution residentSubscription
          scopedReplyFamily interactionNet interactionNetExecution requestMoveExecution
          vatTranslation vatWire calculusWire residentChecker residentCalculus ml_translator list pair

(* The interaction worker checks the incoming control. At the receiving
   vat the addressed row, family expressions and grounds use opcodes 7, 8
   and 17. The reservation compares the complete offer before resolving
   the requested choice in its table. *)
Definition sige_reserve_def:
  sige_reserve bound incoming grant prior cursor published presented fresh fs ed q row journal allow edit =
    sig_reserve_with (soe_deliver bound incoming grant prior cursor) published presented fresh ed
      (sfe_report fs ed q row journal) allow edit
End

Theorem sige_reserve_exact:
  sige_reserve bound incoming grant prior cursor published presented fresh fs ed q row journal allow edit =
  sig_reserve bound incoming grant prior cursor published presented fresh fs ed q row journal allow edit
Proof simp[sige_reserve_def,sig_reserve_def,soe_deliver_exact,sfe_report_exact]
QED

Triviality sige_wait_row:
  sfe_report fs ed q row journal = SFWait slots missing ==> rs_admit q row
Proof Cases_on `ed` >> Cases_on `rs_admit q row` >> simp[sfe_report_def]
QED

(* A reserved lookup identifies three packet results. The interaction worker
   delivered, the vat admitted the addressed return, and the ground check
   returned zero at the current cut. *)
Theorem sige_lookup_packets:
  sige_reserve bound incoming grant prior cursor published presented fresh fs ed q row journal
      allow (SIGRequest id) = SOME (SIGAsk id (r,k,w)) ==>
  AppReturns (LIST_TYPE NUM (soe_route_packet bound incoming grant prior cursor))
    inet_wire_v (LIST_TYPE NUM [2]) /\
  AppReturns (LIST_TYPE NUM (7::(q ++ row))) vat_wire_v (LIST_TYPE NUM [1]) /\
  AppReturns (LIST_TYPE NUM (17::rc_check_packet fs [] (RKnown r k w)
                (RGround (RLit r) (RLit k)))) vat_wire_v (LIST_TYPE NUM [0])
Proof
  strip_tac >>
  `soe_deliver bound incoming grant prior cursor` by
    (Cases_on `soe_deliver bound incoming grant prior cursor` >>
     gvs[sige_reserve_def,sig_reserve_with_def]) >>
  `~MEM (r,k,w) fs /\ ?slots missing.
      sf_gate fs ed q row journal = SFWait slots missing /\
      MEM (id,r,k,w) slots /\ MEM (r,k,w) missing`
    by metis_tac[sige_reserve_exact,sig_current_debt] >>
  `rs_admit q row` by metis_tac[sige_wait_row,sfe_report_exact] >>
  fs[soe_deliver_def,rs_admit_def,worker_returns_exact,wire_contextual_check,rc_answer_def,
     rc_decide_def,rc_context_check_def,rc_type_check_def,rc_infer_def,rc_admits_def]
QED

(* Site 8 asks for the reading 21 supplied by an earlier return. A packet
   from a different connection birth cannot reserve the same displayed choice.
   Funding the reading retires the lookup even if the prior offer is replayed
   on the original connection. *)
Theorem sige_origin_and_funding:
  let route = IRoute 2 1 0 4 31; other = IRoute 2 1 0 4 30;
      q = [1;2;3;4;5;6;8]; journal = [[2;2;4;1;8;5;0;21]];
      offer = SIGOffer (1,2) [9n] sfe_example (SFWait [(3,4,8,7);(8,4,8,21)] [(4,8,21)]) [];
      lookup = (\incoming fs. sige_reserve (SOME route) incoming T (SOME 2) 3
                  offer offer (SOME offer) fs sfe_example q (q ++ [7]) journal
                  (\c a. T) (SIGRequest 8))
  in lookup route [(4,8,7)] = SOME (SIGAsk 8 (4,8,21)) /\
     lookup other [(4,8,7)] = NONE /\
     lookup route [(4,8,7);(4,8,21)] = NONE
Proof simp[LET_THM,sige_reserve_exact,sig_reserve_def,sfe_example_def] >> EVAL_TAC
QED
