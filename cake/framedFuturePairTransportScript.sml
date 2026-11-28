Theory framedFuturePairTransport
Ancestors
  holeFutureRecut holeFutureCertificate holeFutureWire holeFutureWords
  framedFuture framedFutureObservation fieldRegraftArchive fieldRegraftFlight
  fieldRegraftService replyProtocolService replyProtocolWords dependentFrame
  dependentFrameDemand list pair option pred_set

(* Recover this frame's lexical environment only by replaying its issued
   flight. Check the very same archived input prefix and live flight facts
   used by the ordinary framed verifier before examining a pair. *)
Definition ffr_context_def:
  ffr_context base a past p flight =
    case frg_flight flight a of NONE => NONE | SOME (G,env,origin,r,need) =>
      if NULL (df_missing base need) then
        case frg_path env p past of SOME (T,support) => SOME (G,env) | _ => NONE
      else NONE
End

Theorem ffr_context_exact:
  ffr_context base a past p flight = SOME (G,env) <=>
  ?origin r need support. frg_flight flight a = SOME (G,env,origin,r,need) /\
    set need SUBSET set base /\ frg_path env p past = SOME (T,support)
Proof
  Cases_on `frg_flight flight a` >> simp[ffr_context_def] >>
  PairCases_on `x` >> simp[NULL_EQ,df_missing_empty] >>
  Cases_on `set x4 SUBSET set base` >> simp[] >>
  Cases_on `frg_path x1 p past` >> simp[] >- metis_tac[NOT_SOME_NONE] >>
  PairCases_on `x` >> Cases_on `x0'` >> simp[] >> metis_tac[SOME_11,PAIR_EQ]
QED

Definition ffr_wrap_def:
  ffr_wrap n slots frame HFRRejected = HFRRejected /\
  ffr_wrap n slots frame HFRJoined = HFRJoined /\
  ffr_wrap n slots frame (HFRProof proof) = HFRProof (ff_archive 0 n slots proof frame)
End

Theorem ffr_wrap_exact:
  (ffr_wrap n slots frame status = HFRProof bytes <=>
   ?q. status = HFRProof q /\ bytes = ff_archive 0 n slots q frame) /\
  (ffr_wrap n slots frame status = HFRJoined <=> status = HFRJoined) /\
  (ffr_wrap n slots frame status = HFRRejected <=> status = HFRRejected)
Proof Cases_on `status` >> simp[ffr_wrap_def] >> metis_tac[]
QED

Definition ffr_resume_def:
  ffr_resume base n slots proof a past p flight =
    case ffr_context base a past p flight of NONE => HFRRejected | SOME (G,env) =>
      ffr_wrap n slots (rp_archive a past p flight)
        (hfr_check n G env p (MAP RLit past ++ slots) base proof)
End

Definition ffr_check_def:
  ffr_check base archive =
    case ff_read archive of SOME (0,n,slots,proof,a,past,p,flight) =>
      ffr_resume base n slots proof a past p flight
    | _ => HFRRejected
End

Theorem ffr_read:
  ff_read archive = SOME (kind,n,slots,proof,a,past,p,flight) ==>
  ffr_check base archive =
    if kind = 0 then ffr_resume base n slots proof a past p flight else HFRRejected
Proof Cases_on `kind` >> simp[ffr_check_def]
QED

Theorem ffr_archive:
  frg_issued flight ==>
  ffr_check base (ff_archive 0 n slots proof (rp_archive a past p flight)) =
    ffr_resume base n slots proof a past p flight
Proof
  strip_tac >>
  `ff_read (ff_archive 0 n slots proof (rp_archive a past p flight)) =
   SOME (0,n,slots,proof,a,past,p,flight)` by simp[ff_read_exact] >>
  simp[ffr_check_def]
QED

Theorem ffr_resume_exact:
  ffr_resume base n slots old a past p flight = HFRProof bytes <=>
  ?G env inner. ffr_context base a past p flight = SOME (G,env) /\
    hfr_check n G env p (MAP RLit past ++ slots) base old = HFRProof inner /\
    bytes = ff_archive 0 n slots inner (rp_archive a past p flight)
Proof
  Cases_on `ffr_context base a past p flight` >> simp[ffr_resume_def] >>
  PairCases_on `x` >> simp[ffr_wrap_exact]
QED

Theorem ffr_rebuilt:
  ffr_check base archive = HFRProof bytes <=>
  ?n slots old a past p flight G env inner.
    ff_read archive = SOME (0,n,slots,old,a,past,p,flight) /\
    ffr_context base a past p flight = SOME (G,env) /\
    hfr_check n G env p (MAP RLit past ++ slots) base old = HFRProof inner /\
    bytes = ff_archive 0 n slots inner (rp_archive a past p flight)
Proof
  Cases_on `ff_read archive` >> simp[ffr_check_def] >> PairCases_on `x` >>
  Cases_on `x0` >> simp[ffr_resume_exact]
QED

Triviality ffr_inner_checked:
  hfr_check n G env p inputs base old = HFRProof inner ==>
  hfw_wire (hfw_packet base (hfw_archive 0 n G env p inputs inner)) = [1] /\
  hfr_wordpair inner = hfr_wordpair old
Proof
  simp[hfr_check_def,AllCaseEqs()] >> rpt strip_tac >>
  imp_res_tac hfr_make_gate >> gvs[]
QED

(* An untrusted packet may carry stale or incorrect old claims. The newly
   produced packet checks directly at this cut and retains all old bindings,
   branch-clock flight, field prefix, and both concrete parameter words. *)
Theorem ffr_verified:
  ffr_check base archive = HFRProof bytes ==>
    ff_wire (hfw_packet base bytes) = [1] /\ ff_subject bytes = ff_subject archive /\
    ?n slots old inner a past p flight.
      ff_read archive = SOME (0,n,slots,old,a,past,p,flight) /\
      ff_read bytes = SOME (0,n,slots,inner,a,past,p,flight) /\
      hfr_wordpair old = hfr_wordpair inner
Proof
  simp[ffr_rebuilt] >> rpt strip_tac >> gvs[] >>
  imp_res_tac (iffLR ff_read_exact) >>
  imp_res_tac (iffLR ffr_context_exact) >>
  imp_res_tac ffr_inner_checked >>
  gvs[ff_packet_decodes,ff_subject_archive,ff_read_exact] >> metis_tac[ff_funded]
QED

Theorem ffr_move_twice:
  ffr_check mid archive = HFRProof intermediate ==>
  ffr_check final intermediate = ffr_check final archive
Proof
  simp[ffr_rebuilt] >> rpt strip_tac >> gvs[] >>
  imp_res_tac (iffLR ff_read_exact) >> gvs[ffr_archive] >>
  Cases_on `ffr_context final a past p flight` >> simp[ffr_resume_def] >>
  PairCases_on `x` >> simp[] >>
  imp_res_tac (iffLR ffr_context_exact) >> gvs[] >> metis_tac[hfr_move_twice,SOME_11,PAIR_EQ]
QED

(* Without live grounding, different archived runs can present the same
   funding failure. That is not evidence for joining their predicates. *)
Theorem ffr_unfunded:
  ff_read archive = SOME (0,n,slots,proof,a,past,p,flight) /\
  frg_flight flight a = SOME (G,env,origin,r,need) /\ ~(set need SUBSET set base) ==>
  ffr_check base archive = HFRRejected /\
  ff_wire (hfw_packet base archive) = 10 :: df_facts_report (df_missing base need)
Proof
  strip_tac >> imp_res_tac (iffLR ff_read_exact) >>
  gvs[ffr_archive,ffr_resume_def,ffr_context_def,NULL_EQ,df_missing_empty,ff_packet_decodes] >>
  metis_tac[ff_withdrawn_flight]
QED

Theorem ffr_join_exact:
  ff_read archive = SOME (0,n,slots,old,a,past,p,flight) /\
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  frg_path env p past = SOME (T,support) /\ hfr_wordpair old = SOME (u,v) ==>
  (ffr_check base archive = HFRJoined <=>
    hfc_enter n G env p (MAP RLit past ++ slots) base /\ LENGTH u = n /\ LENGTH v = n /\
    !gift. ff_future_head r base gift slots u (rp_archive a past p flight) =
           ff_future_head r base gift slots v (rp_archive a past p flight))
Proof
  strip_tac >>
  `ffr_context base a past p flight = SOME (G,env)` by metis_tac[ffr_context_exact] >>
  `!gift w. ff_future_head r base gift slots w (rp_archive a past p flight) =
     SOME (hfc_screen G env p (MAP RLit past ++ slots) w (gift ++ base))`
    by (simp[ff_future_head_def] >> metis_tac[ff_actual_observation]) >>
  simp[ffr_check_def,ffr_resume_def,ffr_wrap_exact,hfr_check_def,hfr_coalescence]
QED
