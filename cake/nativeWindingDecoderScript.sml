Theory nativeWindingDecoder
Ancestors
  replyUniverseProjection replyProtocolExecution replyProtocolService replyProtocolWords
  replyProtocolCut replyProtocol dependentFrameWords dependentFrameDemand requestTransport residentCalculus list

(* The caller supplies a sign and magnitude as separate natural fields.
   The selected branch asks the current cut for ground confirmation. *)
Definition nwd_ground_def:
  nwd_ground r i = RGround (RLit r) (RVar i)
End

Definition nwd_arm_def:
  nwd_arm r = RPRead (nwd_ground r 0) (RPReturn (nwd_ground r 1) (RVar 0))
End

Definition nwd_source_def:
  nwd_source = RPRead RNat (RPRead RNat
    (RPIf (RVar 1) (RLit 0) (nwd_arm 13) (nwd_arm 14)))
End

Definition nwd_root_def:
  nwd_root (sign:num) = if sign = 0 then 13n else 14
End

Theorem nwd_source_words:
  rp_encode nwd_source =
    [7;8;0;1;13;0;1;7;0;0;6;1;1;13;0;0;7;8;0;1;14;0;1;7;0;0;6;
     1;1;14;0;0;7;5;2;0;1;1;0;2;1;6;2;1;6]
Proof EVAL_TAC
QED

Theorem nwd_checks:
  rp_check_code G nwd_source
Proof EVAL_TAC
QED

Theorem nwd_wait:
  rp_inspect G env nwd_source [sign;m] fs =
    RPWait (nwd_ground (nwd_root sign) 0)
Proof Cases_on `sign` >> EVAL_TAC >> simp[] >> EVAL_TAC
QED

Theorem nwd_address:
  rp_address (m::sign::env) (nwd_ground (nwd_root sign) 0) = [1;nwd_root sign;m] /\
  rp_address (v::m::sign::env) (nwd_ground (nwd_root sign) 1) = [1;nwd_root sign;m]
Proof EVAL_TAC
QED

Theorem nwd_walk:
  rp_walk (nwd_source,env) [sign;m;v] =
    SOME ((RPReturn (nwd_ground (nwd_root sign) 1) (RVar 0),v::m::sign::env),
          [(nwd_root sign,m,v)])
Proof Cases_on `sign` >> EVAL_TAC >> simp[] >> EVAL_TAC
QED

Theorem nwd_inspect:
  rp_inspect G env nwd_source [sign;m;v] fs =
    if MEM (nwd_root sign,m,v) fs then RPYield (nwd_ground (nwd_root sign) 1) v
    else RPGap [(nwd_root sign,m,v)]
Proof
  simp[rp_view_def,nwd_checks,nwd_walk,LET_THM,nwd_ground_def,rp_peek_def,
       requestTransportTheory.rq_env_def,presentationAdmissionTheory.pa_tyfacts_def,
       residentReductionTheory.rc_facts_def,df_missing_def,nub_def] >>
  Cases_on `MEM (nwd_root sign,m,v) fs` >> simp[]
QED

Theorem nwd_yield_iff:
  rp_inspect G env nwd_source [sign;m;v] fs = RPYield (nwd_ground (nwd_root sign) 1) v <=>
    MEM (nwd_root sign,m,v) fs
Proof simp[nwd_inspect] >> Cases_on `MEM (nwd_root sign,m,v) fs` >> simp[]
QED

(* Any accepted host flight, with its complete clock receipt, can carry
   this closed decoder. The receiver asks precisely for the current ground
   witness and can recheck it under a different table when resumed. *)
Theorem nwd_wire:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode i old fresh ds ss fs vs s pre post l r w answer RNat =
    [1;k;src;dst;clock;w0;w1;a0;a1;result] ==>
  let flight = df_frame n tape mode i old fresh ds ss vs s pre post l r w 0 RNat;
      receipt = [1;k;src;dst;clock;w0;w1;a0;a1;result];
      saved = rp_archive answer [sign;m] nwd_source flight;
      root = nwd_root sign in
  rp_wire (rp_packet fs [sign;m] (rp_archive answer [] nwd_source flight)) =
    8 :: (receipt ++ [1;root;m] ++ saved) /\
  rp_wire (rp_packet fs [v] saved) =
    if MEM (root,m,v) fs then 9 :: (receipt ++ [1;root;m;v])
    else [6;1;root;m;v]
Proof
  rpt strip_tac >>
  gvs[rp_packet_decodes,rp_resume_def,dependentFrameWireTheory.df_frame_roundtrip,
      rp_from_receipt_def,rp_present_def,nwd_wait,nwd_inspect,nwd_address,LET_THM] >>
  Cases_on `MEM (nwd_root sign,m,v) fs` >>
  gvs[nwd_address,rp_present_def,dependentFrameTheory.df_facts_report_def]
QED

Theorem nwd_translated =
  PURE_REWRITE_RULE [GSYM translated_reply_words] nwd_wire

Definition nwd_facts_def:
  (nwd_facts : (num # num # num) list) = [(0,13,100);(1,13,101);(2,13,200);(3,13,201);(2,13,202);(3,13,203)]
End

Definition nwd_packet_def:
  nwd_packet grants past extra =
    rp_packet (nwd_facts ++ grants) extra (rp_archive 203 past nwd_source (rup_flight T))
End

Definition nwd_receipt_def:
  (nwd_receipt : num list) = [1;13;0;1;3;100;101;202;203;13]
End

Theorem nwd_native_cases:
  rp_wire (nwd_packet [] [] [0;50]) =
    8 :: (nwd_receipt ++ [1;13;50] ++ rp_archive 203 [0;50] nwd_source (rup_flight T)) /\
  rp_wire (nwd_packet [] [] [1;50]) =
    8 :: (nwd_receipt ++ [1;14;50] ++ rp_archive 203 [1;50] nwd_source (rup_flight T)) /\
  rp_wire (nwd_packet [(13,50,88)] [0;50] [88]) = 9 :: (nwd_receipt ++ [1;13;50;88]) /\
  rp_wire (nwd_packet [(14,50,88)] [1;50] [88]) = 9 :: (nwd_receipt ++ [1;14;50;88]) /\
  rp_wire (nwd_packet [] [1;50] [88]) = [6;1;14;50;88]
Proof EVAL_TAC
QED

Theorem nwd_translated_cases =
  PURE_REWRITE_RULE [GSYM translated_reply_words] nwd_native_cases
