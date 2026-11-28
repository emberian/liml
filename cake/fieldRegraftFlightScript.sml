Theory fieldRegraftFlight
Ancestors
  residentChartWire replyProtocolService replyProtocolRecut replyProtocolPinned
  dependentFlightWire dependentFlightWords dependentFrameService
  dependentFrameWire dependentFrameWords dependentFrame dependentFrameDemand
  replyProtocolCut dependentFrameRepair dependentFrameRunLaws residentChecker
  dependentFrameStatus requestTransport residentCalculus list pair option pred_set

Definition frg_unpack_def:
  frg_unpack (G:rc_ty list) (vs:num list) (need:(num # num # num) list) receipt =
    case receipt of
      [1;k;src;dst;c;w0;w1;a0;a1;v] =>
        SOME (G,v::a0::w0::c::src::vs,[k;src;w0;a0],receipt,need)
    | _ => NONE
End

(* Rehearse a selected issued flight against its own finite demands. A
   consumer receives those demands together with the rehearsal result and
   must discharge them at the receiving cut before it can resume. *)
Definition frg_flight_def:
  frg_flight flight answer =
    case dc_read_issued flight of NONE => NONE |
      SOME (n,tape,m,i,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B) =>
      if m = 1 \/ m = 2 then
        let need = df_required 3 m i old fresh ds ss vs s pre post l r w answer B ;
            receipt = df_run 3 n tape m i old fresh ds ss need vs s pre post l r w answer B
        in frg_unpack (B::rq_context l vs) vs need receipt
      else NONE
End

Theorem frg_unpack_exact:
  frg_unpack context vs needed words = SOME (G,env,anch,receipt,need) <=>
  ?k src dst c w0 w1 a0 a1 v.
    words = [1;k;src;dst;c;w0;w1;a0;a1;v] /\ G = context /\
    env = v::a0::w0::c::src::vs /\ anch = [k;src;w0;a0] /\
    receipt = words /\ need = needed
Proof
  simp[frg_unpack_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem frg_flight_exact:
  frg_flight flight answer = SOME (G,env,anch,receipt,need) <=>
  ?n tape m i old fresh ds ss vs s pre post l r w B k src dst c w0 w1 a0 a1 v.
    (m = 1 \/ m = 2) /\ LENGTH tape = n + 6 /\
    flight = df_frame n tape m i old fresh ds ss vs s pre post l r w 0 B /\
    need = df_required 3 m i old fresh ds ss vs s pre post l r w answer B /\
    df_run 3 n tape m i old fresh ds ss need vs s pre post l r w answer B =
       [1;k;src;dst;c;w0;w1;a0;a1;v] /\
    G = B::rq_context l vs /\ env = v::a0::w0::c::src::vs /\
    anch = [k;src;w0;a0] /\ receipt = [1;k;src;dst;c;w0;w1;a0;a1;v]
Proof
  reverse eq_tac
  >- (strip_tac >> gvs[frg_flight_def,dc_read_issued_def,df_frame_roundtrip,LET_THM,frg_unpack_def]) >>
  Cases_on `dc_read_issued flight` >> simp[frg_flight_def] >>
  PairCases_on `x` >> fs[LET_THM] >>
  simp[AllCaseEqs(),frg_unpack_exact] >> strip_tac >>
  qpat_x_assum `dc_read_issued flight = SOME _`
    (strip_assume_tac o MATCH_MP (iffLR dc_read_issued_exact)) >>
  metis_tac[]
QED

Theorem frg_resume_at_cut:
  frg_flight flight a = SOME (G,env,anch,receipt,need) ==>
  rp_resume fs extra a past p flight =
    if df_missing fs need = [] then
      rp_present G env fs a (past ++ extra) p flight receipt
    else 10::df_facts_report (df_missing fs need)
Proof
  rewrite_tac[frg_flight_exact] >> strip_tac >> gvs[] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM,rp_packet_decodes,NULL_EQ] rpr_pinned_wire]
QED

Theorem frg_resume_funded:
  frg_flight flight a = SOME (G,env,anch,receipt,need) /\ set need SUBSET set fs ==>
  rp_resume fs extra a past p flight = rp_present G env fs a (past ++ extra) p flight receipt
Proof strip_tac >> gvs[GSYM df_missing_empty] >> imp_res_tac frg_resume_at_cut >> simp[]
QED

(* The lower-level native flight call returns the very same receipt, or its
   exact current debt. This equality also exposes the clock in that receipt. *)
Theorem frg_flight_recheck:
  frg_flight flight a = SOME (G,env,anch,receipt,need) ==>
  df_flight_with df_serve (df_return_packet a fs flight) =
    if df_missing fs need = [] then receipt else df_facts_report (df_missing fs need)
Proof
  rewrite_tac[frg_flight_exact] >> strip_tac >>
  gvs[df_flight_return_packet,df_service_resume] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM,NULL_EQ] rpr_recheck_return]
QED

Theorem frg_reproduce_iff:
  frg_flight flight a = SOME (G,env,anch,receipt,need) ==>
  (df_flight_with df_serve (df_return_packet a fs flight) = receipt <=>
   set need SUBSET set fs)
Proof
  strip_tac >> drule frg_flight_recheck >> disch_then (qspec_then `fs` SUBST1_TAC) >>
  `?rest. receipt = 1::rest` by (fs[frg_flight_exact] >> metis_tac[]) >>
  gvs[GSYM df_missing_empty,df_facts_report_def] >> rw[]
QED

(* Replay the issued return at the live cut before interpreting its words
   as lexical variables. Both ends of the archived exchange are grounded. *)
Theorem frg_checked_receipt_current:
  (m = 1 \/ m = 2) /\
  need = df_required 3 m i old fresh ds ss vs s pre post l r w a B /\
  df_run 3 n tape m i old fresh ds ss need vs s pre post l r w a B =
     [1;k;src;dst;c;w0;w1;a0;a1;v] /\ set need SUBSET set live ==>
  rc_sem_env (rc_admits live) (B::rq_context l vs) (rq_env (v::a0::w0::c::src::vs)) /\
  rc_sem_env (rc_admits live) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
  MEM (src,k,w0) live /\ MEM (2+src,k,a0) live /\
  MEM (dst,k,w1) live /\ MEM (2+dst,k,a1) live
Proof
  strip_tac >>
  `df_run 3 n tape m i old fresh ds ss live vs s pre post l r w a B =
      [1;k;src;dst;c;w0;w1;a0;a1;v]` by
    (mp_tac (SPEC_ALL (Q.INST
       [`ph` |-> `3n`,`k` |-> `n:num`,`mode` |-> `m:num`,
        `fs` |-> `need:(num#num#num) list`,`gs` |-> `live:(num#num#num) list`,
        `start` |-> `s:bool`,`out` |-> `[1;k;src;dst;c;w0;w1;a0;a1;v]:num list`]
       df_run_recheck_iff)) >> simp[df_live_result_def,df_missing_empty] >> metis_tac[]) >>
  metis_tac[rp_return_environment,df_run_selected_typed]
QED

Theorem frg_flight_typed_at_cut:
  frg_flight flight answer = SOME (G,env,anch,receipt,need) /\ set need SUBSET set fs ==>
  rc_sem_env (rc_admits fs) G (rq_env env) /\
  ?k src dst c w0 w1 a0 a1 v.
    anch = [k;src;w0;a0] /\ receipt = [1;k;src;dst;c;w0;w1;a0;a1;v] /\
    MEM (src,k,w0) fs /\ MEM (2+src,k,a0) fs /\
    MEM (dst,k,w1) fs /\ MEM (2+dst,k,a1) fs
Proof
  simp[frg_flight_exact] >> strip_tac >> gvs[] >>
  drule_at (Pos (el 3)) frg_checked_receipt_current >> simp[]
QED
