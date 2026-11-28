Theory replyUniverseProjection
Ancestors
  fieldHandoffExample replyProtocolExecution replyProtocolService replyProtocolWords
  dependentFrameWords requestTransport requestMoveExecution vatTranslation list

(* These are the protocol words shared with ReplyUniverseProjection.agda.
   The protocol is authored once. The changed flight supplies its clock. *)
Theorem rup_source_words:
  rp_encode fh_receiver =
   [3;11;0;0;2;0;1;0;5;2;7;0;0;9;1;0;1;0;0;0;4;2;7;2;1;6]
Proof EVAL_TAC
QED

Definition rup_flight_def:
  rup_flight b =
    let t = rq_bit b in
    df_frame 1 [1;13;0;t;2+t;100;100+t] 1 2
      [(2,[b],RAdd (RVar 2) (RLit 10))] [] [] [] [12] F [] []
      (RAdd (RVar 0) (RLit 1)) (RAdd (RLit 1) (RVar 0)) 100 0 RNat
End

Definition rup_packet_def:
  rup_packet b extra_facts =
    let t = rq_bit b in
    rp_packet ([(0,13,100);(1,13,101);(2,13,200);(3,13,201);(2,13,202);(3,13,203)] ++ extra_facts)
      [87+t] (rp_archive (202+t) [47] fh_receiver (rup_flight b))
End

Theorem rup_discharge:
  rp_wire (rup_packet F [(12,49,87)]) = [9;1;13;0;0;2;100;100;202;202;12;1;12;49;87] /\
  rp_wire (rup_packet T [(13,50,88)]) = [9;1;13;0;1;3;100;101;202;203;13;1;13;50;88] /\
  rp_wire (rup_packet F [(13,50,88)]) = [6;1;12;49;87] /\
  rp_wire (rup_packet T [(12,49,87)]) = [6;1;13;50;88]
Proof EVAL_TAC
QED

Theorem rup_translated =
  PURE_REWRITE_RULE [GSYM translated_reply_words] rup_discharge
