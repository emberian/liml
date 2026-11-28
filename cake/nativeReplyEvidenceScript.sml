Theory nativeReplyEvidence
Ancestors
  replyUniverseProjection replyProtocolExecution replyProtocolService
  replyProtocolWords replyProtocolCut replyProtocol requestTransport
  dependentFrameDemand residentCalculus list pair

(* Both ground reads address the first field. Their differing de Bruijn
   indices account for the intervening binders. The numeric return uses the
   later value after the current cut admits both occurrences. *)
Definition nre_at_def:
  nre_at i = RGround (RLit 13) (RAdd (RVar i) (RLit 3))
End

Definition nre_source_def:
  nre_source = RPRead RNat (RPRead (nre_at 0)
    (RPRead (nre_at 1) (RPReturn (nre_at 2) (RVar 0))))
End

Theorem nre_source_words:
  rp_encode nre_source =
    [4;11;0;1;13;0;2;1;3;2;7;0;0;9;1;1;13;0;1;1;3;2;7;
     9;1;1;13;0;0;1;3;2;7;2;1;6]
Proof EVAL_TAC
QED

Theorem nre_checks:
  rp_check_code G nre_source
Proof EVAL_TAC
QED

Theorem nre_walk:
  rp_walk (nre_source,env) [n;v;w] =
  SOME ((RPReturn (nre_at 2) (RVar 0),w::v::n::env),[(13,n+3,v);(13,n+3,w)])
Proof EVAL_TAC
QED

Theorem nre_inspect:
  rp_inspect G env nre_source [n;v;w] fs =
    let holes = df_missing fs [(13,n+3,v);(13,n+3,w)] in
    if NULL holes then RPYield (nre_at 2) w else RPGap holes
Proof
  simp[rp_view_def,nre_checks,nre_walk,LET_THM,nre_at_def,rp_peek_def,
       requestTransportTheory.rq_env_def,presentationAdmissionTheory.pa_tyfacts_def,
       residentReductionTheory.rc_facts_def]
QED

Theorem nre_yield_iff:
  rp_inspect G env nre_source [n;v;w] fs = RPYield (nre_at 2) w <=>
    MEM (13,n+3,v) fs /\ MEM (13,n+3,w) fs
Proof
  rw[nre_inspect,LET_THM,NULL_EQ,df_missing_empty] >> fs[]
QED

Definition nre_packet_def:
  nre_packet n grants =
    rp_packet ([(0,13,100);(1,13,101);(2,13,200);(3,13,201);(2,13,202);(3,13,203)] ++ grants)
      [88] (rp_archive 203 [n;88] nre_source (rup_flight T))
End

Theorem nre_native_cases:
  rp_wire (nre_packet 47 [(13,50,88)]) = [9;1;13;0;1;3;100;101;202;203;13;1;13;50;88] /\
  rp_wire (nre_packet 49 [(13,52,88)]) = [9;1;13;0;1;3;100;101;202;203;13;1;13;52;88] /\
  rp_wire (nre_packet 47 []) = [6;1;13;50;88] /\
  rp_wire (nre_packet 49 [(13,50,88)]) = [6;1;13;52;88]
Proof EVAL_TAC
QED

Theorem nre_translated_cases =
  PURE_REWRITE_RULE [GSYM translated_reply_words] nre_native_cases
