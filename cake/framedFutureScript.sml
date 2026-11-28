Theory framedFuture
Ancestors
  fieldRegraftArchive fieldRegraftFlight fieldRegraftService holeFutureWire
  holeFutureWords holeFutureCertificate holeDonation replyProtocolService
  replyProtocolWords replyProtocolObservation replyProtocolCut replyProtocol
  dependentFrameDemand dependentFrame residentCalculus requestTransport
  calculusPacketCanonical calculusWire list pair option pred_set

(* A proposal supplies expressions for future inputs. Its caller cannot
   supply or replace the historical inputs, result type, or clock. *)
Definition ff_archive_def:
  ff_archive kind n slots proof frame =
    kind :: n :: (rp_flat [rc_pack_args slots;proof] ++ frame)
End

Definition ff_read_def:
  ff_read (kind::n::data) =
    (case rp_read_rows 2 data of SOME ([ts;proof],frame) =>
      (case (hfw_slots ts,frg_read_archive frame) of
         (SOME slots,SOME (a,past,p,flight)) => SOME (kind,n,slots,proof,a,past,p,flight)
       | _ => NONE)
    | _ => NONE) /\
  ff_read _ = NONE
End

Definition ff_serve_def:
  ff_serve base kind n slots proof a past p flight =
    case frg_flight flight a of NONE => [0n] | SOME (G,env,origin,r,need) =>
      let missing = df_missing base need in
      if ~NULL missing then 10 :: df_facts_report missing else
      case frg_path env p past of SOME (T,support) =>
        hfw_serve kind n G env p (MAP RLit past ++ slots) base proof
      | _ => [0]
End

Definition ff_wire_def:
  ff_wire [] = [2n] /\
  ff_wire (nf::data) =
    case rc_read_facts nf data of NONE => [2] | SOME (base,archive) =>
      case ff_read archive of NONE => [2] | SOME (kind,n,slots,proof,a,past,p,flight) =>
        ff_serve base kind n slots proof a past p flight
End

Triviality ff_rows:
  rp_read_rows 2 data = SOME ([ts;proof],frame) <=>
  data = rp_flat [ts;proof] ++ frame
Proof
  eq_tac >- metis_tac[rp_read_rows_conserves] >>
  rw[] >> mp_tac (Q.SPECL [`[ts;proof]`,`frame`] rp_read_rows_write) >> simp[]
QED

Theorem ff_read_exact:
  ff_read bytes = SOME (kind,n,slots,proof,a,past,p,flight) <=>
  frg_issued flight /\ bytes = ff_archive kind n slots proof (rp_archive a past p flight)
Proof
  Cases_on `bytes` >> simp[ff_read_def,ff_archive_def] >>
  Cases_on `t` >> simp[ff_read_def,ff_archive_def,AllCaseEqs(),ff_rows,
    frg_read_archive_exact,hfw_slots_exact] >> metis_tac[]
QED

Theorem ff_packet_decodes:
  frg_issued flight ==>
  ff_wire (hfw_packet base (ff_archive kind n slots proof (rp_archive a past p flight))) =
  ff_serve base kind n slots proof a past p flight
Proof
  strip_tac >>
  `ff_read (ff_archive kind n slots proof (rp_archive a past p flight)) =
    SOME (kind,n,slots,proof,a,past,p,flight)` by simp[ff_read_exact] >>
  simp[ff_wire_def,hfw_packet_def]
QED

Theorem ff_wire_exact:
  out <> [2] ==>
  (ff_wire bytes = out <=>
   ?base kind n slots proof a past p flight. frg_issued flight /\
     bytes = hfw_packet base (ff_archive kind n slots proof (rp_archive a past p flight)) /\
     ff_serve base kind n slots proof a past p flight = out)
Proof
  strip_tac >> reverse eq_tac >- (strip_tac >> gvs[ff_packet_decodes]) >>
  Cases_on `bytes` >> simp[ff_wire_def,AllCaseEqs()] >> rpt strip_tac >>
  gvs[ff_read_exact,rc_read_facts_exact] >> simp[hfw_packet_def] >> metis_tac[]
QED

Theorem ff_withdrawn_flight:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ ~(set need SUBSET set base) ==>
  ff_serve base kind n slots proof a past p flight =
    10 :: df_facts_report (df_missing base need) /\
  rp_wire (rp_packet base extra (rp_archive a past p flight)) =
    10 :: df_facts_report (df_missing base need)
Proof
  strip_tac >> drule frg_resume_at_cut >>
  simp[ff_serve_def,LET_THM,NULL_EQ,df_missing_empty,rp_packet_decodes]
QED

(* Rendering a visible field event also reconstructs the canonical receipt
   and, at an input, the concrete portable continuation carried by opcode 32. *)
Definition ff_render_def:
  ff_render a xs p flight r RPOInvalid = [0n] /\
  ff_render a xs p flight r (RPONeeds ds) = df_facts_report ds /\
  ff_render a xs p flight r (RPOOpen (RPOField address)) =
    8 :: (r ++ hfw_address address ++ rp_archive a xs p flight) /\
  ff_render a xs p flight r (RPOOpen (RPOResult address v)) =
    9 :: (r ++ hfw_address address ++ [v])
End

Triviality ff_address:
  hfw_address (rpo_address vs A) = rp_address vs A
Proof Cases_on `A` >> simp[hfw_address_def,rp_address_def]
QED

Theorem ff_render_exact:
  rp_present G env fs a xs p flight r =
  ff_render a xs p flight r
    (rpo_screen (REVERSE xs ++ env) (rp_inspect G env p xs fs))
Proof Cases_on `rp_inspect G env p xs fs` >> simp[rp_present_def,ff_render_def,ff_address]
QED

Theorem ff_funded:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  frg_path env p past = SOME (T,support) ==>
  ff_serve base kind n slots proof a past p flight =
    hfw_wire (hfw_packet base (hfw_archive kind n G env p (MAP RLit past ++ slots) proof))
Proof simp[ff_serve_def,LET_THM,NULL_EQ,df_missing_empty,hfw_packet_decodes]
QED

Triviality ff_slots:
  MAP (rc_eval e) (MAP RLit past ++ slots) = past ++ MAP (rc_eval e) slots
Proof simp[MAP_MAP_o,combinTheory.o_DEF,rc_eval_def]
QED

Theorem ff_reopen_future:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base ==>
  let extra = MAP (rc_eval (rq_env w)) slots in
  rp_wire (rp_packet (gift ++ base) extra (rp_archive a past p flight)) =
    ff_render a (past ++ extra) p flight r
      (hfc_screen G env p (MAP RLit past ++ slots) w (gift ++ base))
Proof
  strip_tac >>
  `set need SUBSET set (gift ++ base)` by (fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  drule_all frg_resume_funded >>
  simp[rp_packet_decodes,ff_render_exact,hfc_screen_def,LET_THM,ff_slots]
QED

(* Universal prediction applies to the actual next worker response for
   every filling and every monotone donation. A later revocation starts a
   new check at its own cut. *)
Theorem ff_uniform_reopens:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  frg_path env p past = SOME (T,support) /\
  ff_serve base 1 n slots proof a past p flight = 1::hfw_descriptor desc ==>
  !gift w. let extra = MAP (rc_eval (rq_env w)) slots in
    rp_wire (rp_packet (gift ++ base) extra (rp_archive a past p flight)) =
    ff_render a (past ++ extra) p flight r (rpo_at gift desc)
Proof
  strip_tac >>
  `hfw_wire (hfw_packet base (hfw_archive 1 n G env p (MAP RLit past ++ slots) proof)) =
    1::hfw_descriptor desc` by metis_tac[ff_funded] >>
  drule hfw_uniform_future >> strip_tac >>
  simp[LET_THM] >> metis_tac[SIMP_RULE (srw_ss()) [LET_THM] ff_reopen_future]
QED
