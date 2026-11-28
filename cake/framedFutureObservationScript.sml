Theory framedFutureObservation
Ancestors framedFuture fieldRegraftFlight holeFutureWire holeFutureWords holeFutureCertificate
          replyProtocolService replyProtocolObservation dependentFrameDemand dependentFrame
          fieldRegraftArchive replyProtocolWords calculusPacketCanonical calculusWire rich_list list option pred_set

(* Observe the field head of an ordinary response relative to the expected
   receipt. An input carries its own residual archive after the address.
   Distinct past values can therefore give distinct full words even when
   the next question has the same public meaning. *)
Definition ff_head_def:
  ff_head (0::rest) = SOME (NONE:(num # num) option,rest) /\
  ff_head (1::r::k::rest) = SOME (SOME (r,k),rest) /\
  ff_head _ = NONE
End

Definition ff_observe_def:
  ff_observe receipt [] = NONE /\
  ff_observe receipt (tag::words) =
    (if tag = 0 then (if NULL words then SOME RPOInvalid else NONE)
     else if tag = 6 then
       (case words of [] => NONE | n::table =>
          (case rc_read_facts n table of SOME (ds,[]) => SOME (RPONeeds ds) | _ => NONE))
     else if TAKE (LENGTH receipt) words <> receipt then NONE else
       case (tag,ff_head (DROP (LENGTH receipt) words)) of
         (8,SOME (a,tail)) => SOME (RPOOpen (RPOField a))
       | (9,SOME (a,[v])) => SOME (RPOOpen (RPOResult a v))
       | _ => NONE)
End

Triviality ff_head_put:
  ff_head (hfw_address a ++ tail) = SOME (a,tail)
Proof Cases_on `a` >> TRY (PairCases_on `x`) >> simp[hfw_address_def,ff_head_def]
QED

Triviality ff_write_triples:
  !ds. FLAT (MAP (λ(r,k,v). [r;k;v]) ds) = rc_write_facts ds
Proof Induct >> simp[rc_write_facts_def] >> gen_tac >> PairCases_on `h` >> simp[rc_write_facts_def]
QED

Triviality ff_read_facts:
  rc_read_facts (LENGTH ds) (rc_write_facts ds) = SOME (ds,[])
Proof simp[rc_read_facts_exact]
QED

Theorem ff_observe_render:
  ff_observe r (ff_render a xs p flight r screen) = SOME screen
Proof
  Cases_on `screen` >> simp[ff_render_def,ff_observe_def,df_facts_report_def,
    ff_write_triples,ff_read_facts] >>
  rename1 `RPOOpen event` >> Cases_on `event` >>
  pure_rewrite_tac [ff_render_def,ff_observe_def,GSYM APPEND_ASSOC,TAKE_LENGTH_APPEND,
    DROP_LENGTH_APPEND,ff_head_put] >> simp[]
QED

Theorem ff_actual_observation:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base ==>
  ff_observe r (rp_wire (rp_packet (gift ++ base) (MAP (rc_eval (rq_env w)) slots)
                                    (rp_archive a past p flight))) =
    SOME (hfc_screen G env p (MAP RLit past ++ slots) w (gift ++ base))
Proof
  strip_tac >>
  imp_res_tac (SIMP_RULE (srw_ss()) [LET_THM] ff_reopen_future) >>
  metis_tac[ff_observe_render]
QED

Definition ff_future_head_def:
  ff_future_head r base gift slots w frame =
    ff_observe r (rp_wire (rp_packet (gift ++ base) (MAP (rc_eval (rq_env w)) slots) frame))
End

Theorem ff_least_separating_donation:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  frg_path env p past = SOME (T,support) /\
  ff_serve base 0 n slots proof a past p flight = [1] ==>
  ?left right gift ls rs.
    proof = hfw_negative left right gift ls rs /\ LENGTH left = n /\ LENGTH right = n /\
    let frame = rp_archive a past p flight in
      ff_future_head r base gift slots left frame = SOME ls /\
      ff_future_head r base gift slots right frame = SOME rs /\ ls <> rs /\
      !other. ff_future_head r base other slots left frame <>
              ff_future_head r base other slots right frame ==> set gift SUBSET set other
Proof
  strip_tac >>
  `hfw_wire (hfw_packet base (hfw_archive 0 n G env p (MAP RLit past ++ slots) proof)) =
    [1]` by metis_tac[ff_funded] >>
  drule hfw_negative_evidence >> strip_tac >>
  qexistsl_tac [`left`,`right`,`gift`,`ls`,`rs`] >>
  simp[LET_THM,ff_future_head_def] >> metis_tac[ff_actual_observation]
QED

(* Recover the subject of a successful forecast from its bytes. No lexical
   table, clock, old input, or premise about present flight admission is
   required from the caller of the next two theorems. *)
Theorem ff_acceptance:
  ff_serve base kind n slots proof a past p flight = 1::out <=>
  ?G env origin r need support.
    frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
    frg_path env p past = SOME (T,support) /\
    hfw_serve kind n G env p (MAP RLit past ++ slots) base proof = 1::out
Proof
  Cases_on `frg_flight flight a` >> simp[ff_serve_def] >>
  PairCases_on `x` >> simp[LET_THM,NULL_EQ,df_missing_empty] >>
  Cases_on `set x4 SUBSET set base` >> simp[] >>
  Cases_on `frg_path x1 p past` >> simp[] >>
  PairCases_on `x` >> Cases_on `x0'` >> simp[]
QED

Theorem ff_prediction_at_pin:
  frg_issued flight /\
  ff_wire (hfw_packet base (ff_archive 1 n slots proof (rp_archive a past p flight))) =
    1::hfw_descriptor desc ==>
  ?r need. (!gift w. let extra = MAP (rc_eval (rq_env w)) slots in
      rp_wire (rp_packet (gift ++ base) extra (rp_archive a past p flight)) =
        ff_render a (past ++ extra) p flight r (rpo_at gift desc)) /\
    !cut. ~(set need SUBSET set cut) ==>
      ff_wire (hfw_packet cut (ff_archive 1 n slots proof (rp_archive a past p flight))) =
        10 :: df_facts_report (df_missing cut need)
Proof
  strip_tac >>
  `ff_serve base 1 n slots proof a past p flight = 1::hfw_descriptor desc`
    by metis_tac[ff_packet_decodes] >>
  drule (iffLR ff_acceptance) >> strip_tac >> qexistsl_tac [`r`,`need`] >>
  metis_tac[ff_uniform_reopens,ff_withdrawn_flight,ff_packet_decodes]
QED

(* A cooperating custodian can recover the proof's subject before checking
   it at a named local journal revision. The two sized rows exhaust all the
   proposal data, so equality here compares an entire field archive. *)
Definition ff_subject_def:
  ff_subject (kind::n::data) =
    (case rp_read_rows 2 data of SOME (rows,frame) => SOME frame | _ => NONE) /\
  ff_subject _ = NONE
End

Theorem ff_subject_archive:
  ff_subject (ff_archive kind n slots proof frame) = SOME frame
Proof
  simp[ff_archive_def,ff_subject_def] >>
  mp_tac (Q.SPECL [`[rc_pack_args slots;proof]`,`frame`] rp_read_rows_write) >> simp[]
QED

Theorem ff_subject_determines:
  ff_read bytes = SOME (kind,n,slots,proof,a,past,p,flight) ==>
  (ff_subject bytes = SOME pin <=> pin = rp_archive a past p flight)
Proof simp[ff_read_exact] >> strip_tac >> simp[ff_subject_archive] >> metis_tac[]
QED
