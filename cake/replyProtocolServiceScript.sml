Theory replyProtocolService
Ancestors
  replyProtocolWords replyProtocolCut replyProtocol dependentFrameWire dependentFrameWords
  dependentFrameService dependentFlightWire dependentFlightWords dependentFrameRunLaws
  dependentFrameDemand requestTransport residentChecker calculusPacketCanonical calculusWire
  residentCalculus natFrames list option pair

Definition rp_archive_def:
  rp_archive answer fields p flight =
    answer :: LENGTH fields :: (fields ++ rp_encode p ++ flight)
End

Definition rp_packet_def:
  rp_packet fs extra archive =
    LENGTH fs :: LENGTH extra :: (rc_write_facts fs ++ extra ++ archive)
End

Definition rp_address_def:
  rp_address vs RNat = [0n] /\
  rp_address vs (RGround r k) = [1;rc_eval (rq_env vs) r;rc_eval (rq_env vs) k]
End

(* The old callback runs on its transported answer first. The next protocol
   receives the callback result as its nearest variable, followed by the
   transported answer, archived warrant, full clock, source port and locals. *)
Definition rp_present_def:
  rp_present G env fs answer fields p flight receipt =
    case rp_inspect G env p fields fs of
      RPBad => [0n]
    | RPGap holes => df_facts_report holes
    | RPWait A => 8 :: (receipt ++ rp_address (REVERSE fields ++ env) A ++
                         rp_archive answer fields p flight)
    | RPYield A v => 9 :: (receipt ++ rp_address (REVERSE fields ++ env) A ++ [v])
End

Definition rp_from_receipt_def:
  rp_from_receipt G vs fs answer fields p flight receipt =
    case receipt of
      [1;k;src;dst;clock;w0;w1;a0;a1;v] =>
        rp_present G (v::a0::w0::clock::src::vs) fs answer fields p flight receipt
    | _ => 10n :: receipt
End

(* The archive keeps no admission table. Its flight is parsed again to recover
   the original result type and lexical values. Native 29 checks the same offer
   and both shores' current authority before the stream can advance. *)
Definition rp_resume_def:
  rp_resume fs extra answer before p flight =
    case df_parse_frame flight of NONE => [2n] |
      SOME (n,tape,m,sel,old,fresh,donors,seams,vs,start,pre,post,l,r,w,a,B) =>
      if m = 0 \/ a <> 0 \/ LENGTH tape <> n + 6 then [2] else
      let receipt = df_run 3 n tape m sel old fresh donors seams fs vs start pre post l r w answer B
      in rp_from_receipt (B::rq_context l vs) vs fs answer (before ++ extra) p flight receipt
End

Definition rp_wire_def:
  rp_wire (nf::nx::data) =
    (case rc_read_facts nf data of NONE => [2n] | SOME (fs,rest) =>
     case take_fields nx rest of NONE => [2] | SOME (extra,archive) =>
     case archive of answer::np::payload =>
       (case take_fields np payload of NONE => [2] | SOME (past,code) =>
        case rp_parse code of NONE => [2] | SOME (p,flight) =>
          rp_resume fs extra answer past p flight)
     | _ => [2]) /\
  rp_wire _ = [2]
End

Theorem rp_packet_decodes:
  rp_wire (rp_packet fs extra (rp_archive answer past p flight)) =
    rp_resume fs extra answer past p flight
Proof
  simp[rp_packet_def,rp_archive_def,rp_wire_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_fields_append,rc_read_facts_exact,rp_parse_exact]
QED

Theorem rp_resume_canonical:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 ==>
  let flight = df_frame n tape mode sel old fresh donors seams vs start pre post l r w 0 B in
  rp_resume fs extra answer past p flight =
    rp_from_receipt (B::rq_context l vs) vs fs answer (past ++ extra) p flight
      (df_flight_with df_serve (df_return_packet answer fs flight))
Proof
  rpt strip_tac >> gvs[rp_resume_def,LET_THM,df_frame_roundtrip,df_flight_return_packet,
     df_service_resume]
QED

Theorem rp_native_wait:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode sel old fresh donors seams fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] /\
  rp_inspect (B::rq_context l vs) (v::a0::w0::c::src::vs) p (past ++ extra) fs = RPWait A ==>
  let flight = df_frame n tape mode sel old fresh donors seams vs s pre post l r w 0 B in
  rp_wire (rp_packet fs extra (rp_archive a past p flight)) =
    8 :: ([1;k;src;dst;c;w0;w1;a0;a1;v] ++
          rp_address (REVERSE (past ++ extra) ++ (v::a0::w0::c::src::vs)) A ++
          rp_archive a (past ++ extra) p flight)
Proof
  rpt strip_tac >> gvs[rp_packet_decodes,rp_resume_def,df_frame_roundtrip,rp_from_receipt_def,
     rp_present_def,LET_THM]
QED

(* Reading the yielded address on the wire gives a closed type. An arbitrary
   checkpoint prefix can neither mint membership nor move it to a new root. *)
Theorem rp_closed_ground_yield:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode sel old fresh donors seams fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] /\
  rp_inspect (B::rq_context l vs) (v::a0::w0::c::src::vs) p (past ++ extra) fs =
    RPYield (RGround root key) result ==>
  let env = rq_env (REVERSE (past ++ extra) ++ (v::a0::w0::c::src::vs));
      flight = df_frame n tape mode sel old fresh donors seams vs s pre post l r w 0 B in
    rp_wire (rp_packet fs extra (rp_archive a past p flight)) =
      [9;1;k;src;dst;c;w0;w1;a0;a1;v;1;rc_eval env root;rc_eval env key;result] /\
    MEM (rc_eval env root,rc_eval env key,result) fs
Proof
  strip_tac >>
  `rc_sem_env (rc_admits fs) (B::rq_context l vs) (rq_env (v::a0::w0::c::src::vs))`
    by metis_tac[rp_return_environment] >>
  `rc_sem_type (rc_admits fs) (rq_env (REVERSE (past ++ extra) ++ (v::a0::w0::c::src::vs)))
       (RGround root key) result` by metis_tac[rp_yield_typed] >>
  gvs[rp_packet_decodes,rp_resume_def,df_frame_roundtrip,rp_from_receipt_def,
      rp_present_def,rp_address_def,LET_THM,rc_admits_def] >>
  simp[REVERSE_APPEND,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED
