Theory framedAdaptiveMergeExample
Ancestors replyAdaptiveCuts fieldCheckpointMergeExample fieldHandoffExample framedAdaptive framedFutureObservation
          fieldRegraftService replyAdaptive replyProtocolObservation replyProtocolService
          dependentFrame dependentFrameService requestMoveExecution vatWire vatTranslation list pred_set

(* This is the surviving field archive produced by both opcode-36 regrafts
   in fcm_regraft_both. Both parties retain their own funded fact cut. *)
Definition fam_view_def:
  fam_view = ffa_wire_view (fcm_receipt 4) 200 [4] fh_receiver (fcm_flight [F;F])
End

Triviality fam_worker:
  AppReturns (LIST_TYPE NUM (32::ws)) vat_wire_v (LIST_TYPE NUM out) <=> rp_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem fam_open_at_every_gift:
  rp_wire (rp_packet (gift ++ fcm_cut z) [] fcm_archive) = fcm_open
Proof
  simp[rp_packet_decodes,rp_resume_def,fcm_archive_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> simp[MEM_APPEND,fcm_cut_def,fcm_base_def]
QED

Theorem fam_answer_at_every_gift:
  rp_wire (rp_packet (gift ++ fcm_cut z) [w] fcm_archive) =
    if w = z \/ MEM (4,8,w) gift then 9 :: (fcm_receipt 4 ++ [1;4;8;w])
    else df_facts_report [(4,8,w)]
Proof
  simp[rp_packet_decodes,rp_resume_def,fcm_archive_def,fcm_flight_def,LET_THM] >>
  EVAL_TAC >> simp[MEM_APPEND,fcm_cut_def,fcm_base_def] >>
  Cases_on `w = z` >> Cases_on `MEM (4,8,w) gift` >> gvs[] >> EVAL_TAC
QED

Theorem fam_same_question:
  fam_view ([],gift ++ fcm_cut z) = RPOOpen (RPOField (SOME (4,8)))
Proof
  simp[fam_view_def,ffa_wire_view_def,GSYM fcm_archive_def,fam_open_at_every_gift,
       fcm_open_def,fcm_receipt_def,ff_observe_def,ff_head_def]
QED

Theorem fam_legal_send:
  rpa_next ([],gift ++ fcm_cut z) (fam_view ([],gift ++ fcm_cut z)) (RPASend w) =
    if w = z \/ MEM (4,8,w) gift then SOME ([w],gift ++ fcm_cut z) else NONE
Proof
  simp[fam_same_question,rpa_next_def,MEM_APPEND,fcm_cut_def,fcm_base_def] >> metis_tac[]
QED

Theorem fam_enabled_iff_worker:
  (IS_SOME (rpa_next ([],gift ++ fcm_cut z) (fam_view ([],gift ++ fcm_cut z)) (RPASend w)) <=>
   ?rest. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut z) [w] fcm_archive))
                     vat_wire_v (LIST_TYPE NUM (9::rest)))
Proof
  simp[fam_legal_send,fam_worker,fam_answer_at_every_gift,df_facts_report_def] >>
  Cases_on `w = z \/ MEM (4,8,w) gift` >> simp[]
QED

Triviality fam_enabled_membership:
  IS_SOME (rpa_next ([],gift ++ fcm_cut z) (fam_view ([],gift ++ fcm_cut z)) (RPASend w)) <=>
  w = z \/ MEM (4,8,w) gift
Proof Cases_on `w = z \/ MEM (4,8,w) gift` >> simp[fam_legal_send]
QED

Theorem fam_common_value:
  ((?r. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut x) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::r))) /\
   (?s. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut y) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::s)))) <=>
  MEM (4,8,w) gift \/ w = x /\ w = y
Proof
  simp[GSYM fam_enabled_iff_worker,fam_enabled_membership] >> metis_tac[]
QED

Theorem fam_enabled_sets:
  (!w. IS_SOME (rpa_next ([],gift ++ fcm_cut x) (fam_view ([],gift ++ fcm_cut x)) (RPASend w)) =
       IS_SOME (rpa_next ([],gift ++ fcm_cut y) (fam_view ([],gift ++ fcm_cut y)) (RPASend w))) <=>
   x = y \/ MEM (4,8,x) gift /\ MEM (4,8,y) gift
Proof simp[fam_enabled_membership] >> metis_tac[]
QED

Theorem fam_first_joint_after_donation:
  (?w r s. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut 41) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::r)) /\
           AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut 73) [w] fcm_archive))
              vat_wire_v (LIST_TYPE NUM (9::s))) <=>
  ?w. MEM (4,8,w) gift
Proof
  `!w. ((?r. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut 41) [w] fcm_archive))
                    vat_wire_v (LIST_TYPE NUM (9::r))) /\
        (?s. AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ fcm_cut 73) [w] fcm_archive))
                    vat_wire_v (LIST_TYPE NUM (9::s)))) <=> MEM (4,8,w) gift`
    by (simp[fam_common_value] >> decide_tac) >>
  metis_tac[]
QED

Theorem fam_one_common_without_parity:
  let gift = [(4n,8n,9n)] in
    rp_wire (rp_packet (gift ++ fcm_cut 41) [9] fcm_archive) =
      9 :: (fcm_receipt 4 ++ [1;4;8;9]) /\
    rp_wire (rp_packet (gift ++ fcm_cut 73) [9] fcm_archive) =
      9 :: (fcm_receipt 4 ++ [1;4;8;9]) /\
    IS_SOME (rpa_next ([],gift ++ fcm_cut 41) (fam_view ([],gift ++ fcm_cut 41)) (RPASend 41)) /\
    ~IS_SOME (rpa_next ([],gift ++ fcm_cut 73) (fam_view ([],gift ++ fcm_cut 73)) (RPASend 41))
Proof simp[LET_THM,fam_answer_at_every_gift,fam_legal_send] >> EVAL_TAC
QED

Theorem fam_common_cut_equality:
  set (gift ++ fcm_cut x) = set (gift ++ fcm_cut y) <=>
    x = y \/ MEM (4,8,x) gift /\ MEM (4,8,y) gift
Proof
  simp[EXTENSION,MEM_APPEND,fcm_cut_def,fcm_base_def] >> metis_tac[pairTheory.PAIR_EQ,DECIDE ``4n <> 2 /\ 4n <> 0``]
QED

(* Decode the flight and discharge both copies of each warrant fact. *)
Triviality fam_flight:
  ?G env origin need. frg_flight (fcm_flight [F;F]) 200 =
    SOME (G,env,origin,fcm_receipt 4,need) /\ set need = set fcm_base
Proof EVAL_TAC >> simp[EXTENSION] >> metis_tac[]
QED

Triviality fam_funded_trace:
  frg_flight (fcm_flight [F;F]) 200 = SOME (G,env,origin,fcm_receipt 4,need) /\
  set need SUBSET set facts ==>
  rpa_trace fam_view ([],facts) ms = rpa_trace (rpa_pin G env fh_receiver [4]) ([],facts) ms
Proof
  strip_tac >>
  `rpa_same fam_view (rpa_pin G env fh_receiver [4]) ([],facts)`
    suffices_by metis_tac[rpa_same_def] >>
  simp[rpa_adaptive_exact,fam_view_def] >> metis_tac[ffa_wire_strategies]
QED

Triviality fam_two_domains:
  rac_same v l u r ==>
   (IS_SOME (rpa_next l (v l) m) <=> IS_SOME (rpa_next r (u r) m))
Proof
  strip_tac >> drule (iffLR rac_unfold) >> strip_tac >>
  first_x_assum (qspec_then `m` mp_tac) >>
  Cases_on `rpa_next l (v l) m` >> Cases_on `rpa_next r (u r) m` >> gvs[]
QED

Theorem fam_shared_donation_exact:
  rac_same fam_view ([],gift ++ fcm_cut x) fam_view ([],gift ++ fcm_cut y) <=>
  x = y \/ MEM (4,8,x) gift /\ MEM (4,8,y) gift
Proof
  eq_tac
  >- (rewrite_tac[GSYM fam_enabled_sets] >> metis_tac[fam_two_domains]) >>
  disch_tac >>
  `set (gift ++ fcm_cut x) = set (gift ++ fcm_cut y)` by metis_tac[fam_common_cut_equality] >>
  strip_assume_tac fam_flight >>
  `set need SUBSET set (gift ++ fcm_cut x) /\ set need SUBSET set (gift ++ fcm_cut y)`
    by simp[fcm_cut_def,SUBSET_DEF,MEM_APPEND] >>
  `rac_same (rpa_pin G env fh_receiver [4]) ([],gift ++ fcm_cut x)
            (rpa_pin G env fh_receiver [4]) ([],gift ++ fcm_cut y)`
    by metis_tac[rac_same_cut_set] >>
  qpat_x_assum `rac_same _ _ _ _` (assume_tac o REWRITE_RULE [rac_same_def]) >>
  rewrite_tac[rac_same_def] >> metis_tac[fam_funded_trace]
QED

(* A single addressed donation makes some common successful send possible.
   Matching *all* finite interactions requires both original witnesses. *)
Theorem fam_regraft_repair:
  AppReturns (LIST_TYPE NUM (36 :: fcm_packet [] 5 41)) vat_wire_v
    (LIST_TYPE NUM (frg_success [4] fcm_open)) /\
  AppReturns (LIST_TYPE NUM (36 :: fcm_packet [F] 9 73)) vat_wire_v
    (LIST_TYPE NUM (frg_success [4] fcm_open)) /\
  ((!plan. rpa_play fam_view ([],gift ++ fcm_cut 41) [] plan =
          rpa_play fam_view ([],gift ++ fcm_cut 73) [] plan) =
   ((4,8,41) IN set gift /\ (4,8,73) IN set gift))
Proof simp[fcm_regraft_both,GSYM rac_adaptive_exact,fam_shared_donation_exact]
QED
