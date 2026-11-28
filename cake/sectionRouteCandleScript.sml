Theory sectionRouteCandle
Ancestors sectionRoutePacket sectionRouteLookup sectionRouteClaims presentedClockMergeExecution
          presentedClockMergeWire presentedClockMergeReport presentedClockMergeSummary
          presentedClockMergeFibers presentedClockMergeReadback presentedClockMergeSupport
          scopedDebtCandle commonWitness witnessScope receiptExchange vatWire vatTranslation
          requestMoveExecution ml_translator list pair option arithmetic

(* Both released operations: the first determines the selected class and
   its admitted indexed rows. The second checks one shared reroute rank
   against the locally reconstructed, scoped Candle acceptance table. *)
Definition srcp_checked_def:
  srcp_checked dict basis key classId bytes name accept cohort here certified w <=>
    ?recd ts. srp_lookup classId bytes = SOME recd /\ srl_open dict recd = SOME ts /\
      AppReturns
        (LIST_TYPE NUM (common_packet w certified here
          (src_rows name accept cohort (srl_choices basis key 0 ts))))
        vat_wire_v (LIST_TYPE NUM [1;0])
End

Theorem srcp_check_offer:
  srcp_checked dict basis key c bytes name accept cohort here certified w <=>
  here = certified /\ cohort <> [] /\
  ?recd offer. srp_lookup c bytes = SOME recd /\
               srl_reroute dict basis key w recd = SOME (SOME offer) /\
               EVERY (λold. accept old offer) cohort
Proof
  simp[srcp_checked_def,worker_returns_exact,wire_common_witness,src_decision,srl_reroute_def,
       OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem srcp_two_workers:
  AppReturns (LIST_TYPE NUM (pcm_packet mode (LENGTH dict) reps bs rows)) pcm_wire_v
             (LIST_TYPE NUM bytes) ==>
  let ts = srl_addresses dict (pcmv_local reps c rows) in
  (srcp_checked dict basis key c bytes name accept cohort here certified w <=>
   pcmv_valid mode (LENGTH dict) reps bs rows /\ (mode <> 2 \/ pcmv_mixed bs reps = NONE) /\
   MEM c (pcmv_groups reps) /\ pcmv_selected mode reps bs c /\ here = certified /\ cohort <> [] /\
   ?i t. i < LENGTH ts /\ EL i ts = t /\ basis t = key /\
         w = LENGTH (FILTER (λu. basis u = key) (TAKE i ts)) /\ EVERY (λold. accept old (i,t)) cohort)
Proof
  strip_tac >> drule srp_native_lookup >> disch_then (qspec_then ‘c’ assume_tac) >>
  Cases_on ‘pcmv_valid mode (LENGTH dict) reps bs rows /\
            (mode <> 2 \/ pcmv_mixed bs reps = NONE) /\ MEM c (pcmv_groups reps)’ >>
  fs[] >> simp[srcp_check_offer,LET_THM] >>
  simp[EXISTS_PROD,SIMP_RULE (srw_ss()) [LET_THM] srl_reroute_ordinal] >> metis_tac[]
QED

(* The host's independent Candle replay is a separate premise. The ordinary
   profile's per-case position proofs and the quote's exact scope are pinned
   here alongside the native physical offer and the actual continuation tests. *)
Theorem srcp_receiver_replay:
  srl_open dict recd = SOME ts ==>
  let claims = src_rows name accept cohort (srl_choices basis key 0 ts) in
  (sdc_valid verify here claims w job <=>
   verify here claims w job.selections job.proof_id /\ job.candidate = w /\ job.cases = claims /\
   valid_picks w job.selections claims /\ here = job.scope /\ cohort <> [] /\
   ?offer. srl_reroute dict basis key w recd = SOME (SOME offer) /\
           EVERY (λold. accept old offer) cohort)
Proof simp[LET_THM,sdc_valid_exact,src_decision,srl_reroute_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteCandle");
