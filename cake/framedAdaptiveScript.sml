Theory framedAdaptive
Ancestors replyAdaptive framedFuture framedFutureObservation framedFutureExample
          fieldRegraftFlight replyProtocolService replyProtocolWords
          replyProtocolObservation holeFutureWords dependentFrameService list pred_set

(* Re-open an original pin, supplying the accumulated suffix. THE is used
   only under the flight-and-funding hypotheses proved below. *)
Definition ffa_wire_view_def:
  ffa_wire_view r a past p flight (xs,fs) =
    THE (ff_observe r (rp_wire (rp_packet fs xs (rp_archive a past p flight))))
End

Theorem ffa_wire_render:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  rp_wire (rp_packet fs xs (rp_archive a past p flight)) =
  ff_render a (past ++ xs) p flight r (rpa_pin G env p past (xs,fs))
Proof
  strip_tac >> simp[rp_packet_decodes] >> drule_all frg_resume_funded >>
  simp[ff_render_exact,rpa_pin_def,rpo_adequate]
QED

(* A field continuation carried in actual result bytes can replace the
   starting pin and accumulated prefix in every subsequent packet. *)
Theorem ffa_emitted_continuation:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  rpa_pin G env p past (xs,fs) = RPOOpen (RPOField addr) ==>
  rp_wire (rp_packet fs xs (rp_archive a past p flight)) =
    8 :: (r ++ hfw_address addr ++ rp_archive a (past ++ xs) p flight) /\
  (!cut more. rp_wire (rp_packet cut more (rp_archive a (past ++ xs) p flight)) =
              rp_wire (rp_packet cut (xs ++ more) (rp_archive a past p flight)))
Proof
  strip_tac >> conj_tac
  >- (drule_all ffa_wire_render >> simp[ff_render_def]) >>
  simp[rp_packet_decodes,rp_resume_def,LET_THM] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem ffa_wire_observed:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  ffa_wire_view r a past p flight (xs,fs) = rpa_pin G env p past (xs,fs)
Proof strip_tac >> drule_all ffa_wire_render >> simp[ffa_wire_view_def,ff_observe_render]
QED

Theorem ffa_wire_strategies:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base ==>
  !plan. rpa_play (ffa_wire_view r a past p flight) ([],base) [] plan =
         rpa_play (rpa_pin G env p past) ([],base) [] plan
Proof
  strip_tac >>
  `!xs gift. ffa_wire_view r a past p flight (xs,gift ++ base) =
             rpa_pin G env p past (xs,gift ++ base)` by
    (rpt gen_tac >> irule ffa_wire_observed >> simp[] >>
     fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  metis_tac[rpa_growing_congruence,APPEND,rpa_adaptive_exact]
QED

(* These are the two accepted flights of framedFutureExample. Any first
   natural value returns the same typed question. Its payload is a different
   portable continuation on each side. *)
Theorem ffa_first_prefix:
  rp_wire (rp_packet (gift ++ ffx_cut) [x]
    (rp_archive 203 [] ffx_schema (ffx_flight 2 [T;F]))) =
    8 :: (ffx_receipt 5 ++ [0] ++ rp_archive 203 [x] ffx_schema (ffx_flight 2 [T;F])) /\
  rp_wire (rp_packet (gift ++ ffx_cut) [x]
    (rp_archive 203 [] ffx_schema (ffx_flight 3 [F;T]))) =
    8 :: (ffx_receipt 6 ++ [0] ++ rp_archive 203 [x] ffx_schema (ffx_flight 3 [F;T]))
Proof
  rewrite_tac[rp_packet_decodes] >> EVAL_TAC >>
  simp[MEM_APPEND,ffx_cut_def,ffx_revoked_def,rp_address_def]
QED

Theorem ffa_heads_now:
  ffa_wire_view (ffx_receipt 5) 203 [] ffx_schema (ffx_flight 2 [T;F]) ([x],gift ++ ffx_cut) =
    RPOOpen (RPOField NONE) /\
  ffa_wire_view (ffx_receipt 6) 203 [] ffx_schema (ffx_flight 3 [F;T]) ([x],gift ++ ffx_cut) =
    RPOOpen (RPOField NONE)
Proof
  simp[ffa_wire_view_def,ffa_first_prefix,ff_observe_def,ff_head_def,ffx_receipt_def]
QED

Theorem ffa_heads_later:
  ffa_wire_view (ffx_receipt 5) 203 [47] ffx_schema (ffx_flight 2 [T;F]) ([x],gift ++ ffx_cut) =
    RPOOpen (RPOResult NONE (47+x)) /\
  ffa_wire_view (ffx_receipt 6) 203 [47] ffx_schema (ffx_flight 3 [F;T]) ([x],gift ++ ffx_cut) =
    RPOOpen (RPOResult NONE 47)
Proof simp[ffa_wire_view_def,ffx_deliver_choice,ff_observe_def,ff_head_def,ffx_receipt_def]
QED

Theorem ffa_wire_repin:
  ffa_wire_view r a (past ++ xs) p flight (more,cut) =
  ffa_wire_view r a past p flight (xs ++ more,cut)
Proof
  simp[ffa_wire_view_def,rp_packet_decodes,rp_resume_def,LET_THM] >>
  BasicProvers.every_case_tac >> simp[]
QED

(* Reopen the two actual emitted archives. Every larger cut still presents
   the same next question even though sending nine elicits different values. *)
Theorem ffa_strict_continuations:
  let l = ffa_wire_view (ffx_receipt 5) 203 [47] ffx_schema (ffx_flight 2 [T;F]);
      r = ffa_wire_view (ffx_receipt 6) 203 [47] ffx_schema (ffx_flight 3 [F;T]) in
    (!gift. l ([],gift ++ ffx_cut) = RPOOpen (RPOField NONE) /\
            r ([],gift ++ ffx_cut) = RPOOpen (RPOField NONE)) /\
    rpa_trace l ([],ffx_cut) [RPASend 9] =
       [RPOOpen (RPOField NONE);RPOOpen (RPOResult NONE 56)] /\
    rpa_trace r ([],ffx_cut) [RPASend 9] =
       [RPOOpen (RPOField NONE);RPOOpen (RPOResult NONE 47)] /\
    ~rpa_same l r ([],ffx_cut)
Proof
  `!r a x p flight cut. ffa_wire_view r a [x] p flight ([],cut) =
                       ffa_wire_view r a [] p flight ([x],cut)`
     by metis_tac[ffa_wire_repin,APPEND_NIL,APPEND] >>
  `!gift. ffa_wire_view (ffx_receipt 5) 203 [47] ffx_schema (ffx_flight 2 [T;F]) ([],gift ++ ffx_cut) =
             RPOOpen (RPOField NONE) /\
          ffa_wire_view (ffx_receipt 6) 203 [47] ffx_schema (ffx_flight 3 [F;T]) ([],gift ++ ffx_cut) =
             RPOOpen (RPOField NONE)` by metis_tac[ffa_heads_now] >>
  `!gift. ffa_wire_view (ffx_receipt 5) 203 [47] ffx_schema (ffx_flight 2 [T;F]) ([9],gift ++ ffx_cut) =
             RPOOpen (RPOResult NONE 56) /\
          ffa_wire_view (ffx_receipt 6) 203 [47] ffx_schema (ffx_flight 3 [F;T]) ([9],gift ++ ffx_cut) =
             RPOOpen (RPOResult NONE 47)` by simp[ffa_heads_later] >>
  pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC `[]`) >>
  first_assum (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC `[]`) >>
  simp[LET_THM,rpa_trace_def,rpa_next_def,rpa_same_def] >>
  qexists_tac `[RPASend 9]` >> simp[rpa_trace_def,rpa_next_def]
QED

(* Both opcode-38 forecasts really do certify this same immediate head,
   uniformly over the one proposed filling. The next opcode-32 exchange
   can nevertheless separate the actual continuations they predict. *)
Theorem ffa_both_forecast_field:
  ff_wire (hfw_packet ffx_cut (ff_archive 1 1 [RVar 0] [0]
    (rp_archive 203 [] ffx_schema (ffx_flight 2 [T;F])))) =
    1 :: hfw_descriptor (SOME (RPOField NONE,[])) /\
  ff_wire (hfw_packet ffx_cut (ff_archive 1 1 [RVar 0] [0]
    (rp_archive 203 [] ffx_schema (ffx_flight 3 [F;T])))) =
    1 :: hfw_descriptor (SOME (RPOField NONE,[]))
Proof EVAL_TAC
QED
