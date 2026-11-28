Theory presentedClockStreamGuardExecution
Ancestors presentedClockStreamGuardRejection presentedClockStreamGuardNative presentedClockStreamGuardPartition
          presentedClockStreamPresentation presentedClockStreamRelators presentedClockStreamProduct
          presentedClockDiagonal presentedClockMergeExecution presentedClockPartitionExecution
          presentedClockPartitionWordsComplete presentedClockPartitionRows
          presentedClockObservationSquares presentedClockObservation list pair relation

(* Both sides are AppReturns for the actual independently translated workers. *)
Theorem psq_native_guards =
  REWRITE_RULE [GSYM pcp_native_packet_accept,GSYM pcm_native_packet] psq_checked_guards

Theorem psq_wire_legal:
  EVERY (λ(u,v). pco_legal (GENLIST I k) u /\ pco_legal (GENLIST I k) v) eqs ==>
  pcw_legal k (psq_wire eqs)
Proof simp[pcw_legal_exact,psq_inverse_def,EVERY_MEM,MEM_MAP,FORALL_PROD,EXISTS_PROD] >>
  metis_tac[pcs_inverse_legal]
QED

(* Certificate synthesis can be performed externally. For a well-formed
   presentation, the pair admits an accepting certificate exactly when readback
   factors through all contextual word equations, including free cancellation. *)
Theorem psq_native_presentation:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!d. d<n ==> f d<m) /\
  EVERY (λ(u,v). pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) v) eqs ==>
  ((?reps cert report.
     AppReturns (LIST_TYPE NUM (pcp_packet (n*m) (pcd_tables n m os ns) (psq_wire eqs) reps cert))
       pcp_wire_v (LIST_TYPE NUM [1]) /\
     AppReturns (LIST_TYPE NUM (pcm_packet 2 0 reps (psq_bits n m f) []))
       pcm_wire_v (LIST_TYPE NUM (pcmv_report report))) <=>
   !x y. RTC (psd_step (GENLIST I (LENGTH os)) eqs) x y ==>
         pcr_equal (GENLIST I n) (psd_image (psq_chart os) (psq_chart ns) f x)
                                 (psd_image (psq_chart os) (psq_chart ns) f y))
Proof
  strip_tac >> rewrite_tac [pcp_native_packet_accept,pcm_native_packet] >>
  `pcr_chart (GENLIST I n) (GENLIST I (LENGTH os)) (psq_chart ns) /\
    pcr_chart (GENLIST I m) (GENLIST I (LENGTH os)) (psq_chart os)` by metis_tac[psq_chart_valid] >>
  `psr_maps (GENLIST I n) (GENLIST I m) f` by simp[psr_maps_def,MEM_GENLIST] >>
  `pcw_actions (n*m) (pcd_tables n m os ns) /\ pcw_legal (LENGTH (pcd_tables n m os ns)) (psq_wire eqs)`
      by metis_tac[pcd_tables_actions,pcd_tables_length,psq_wire_legal] >>
  `?reps cert. pcp_words_check (n*m) (pcd_tables n m os ns) (psq_wire eqs) reps cert`
     by metis_tac[pcp_words_certificate_exists] >>
  `EVERY (λ(u,v). psr_guard (GENLIST I n) (GENLIST I m) (GENLIST I (LENGTH os))
                         (psq_chart os) (psq_chart ns) f u v) eqs <=>
    !x y. RTC (psd_step (GENLIST I (LENGTH os)) eqs) x y ==>
         pcr_equal (GENLIST I n) (psd_image (psq_chart os) (psq_chart ns) f x)
                                 (psd_image (psq_chart os) (psq_chart ns) f y)`
        by (irule psd_presentation_exact >> metis_tac[]) >>
  pop_assum (fn th => pure_once_rewrite_tac [GSYM th]) >> metis_tac[psq_checked_guards]
QED

(* A refused native packet returns the class label and two physical members.
   Every valid explanation between those members exposes a replay record. *)
Theorem psq_native_replay =
  REWRITE_RULE [GSYM pcp_native_packet_accept, GSYM pcm_native_packet] psq_replay_all_paths

Theorem psq_native_rejection =
  REWRITE_RULE [GSYM pcp_native_packet_accept, GSYM pcm_native_packet] psq_complete_rejection
