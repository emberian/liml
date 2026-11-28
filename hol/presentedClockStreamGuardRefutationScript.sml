Theory presentedClockStreamGuardRefutation
Ancestors presentedClockStreamGuardNative presentedClockStreamGuardPartition
          presentedClockStreamProduct presentedClockStreamPresentation presentedClockDiagonal
          presentedClockObservationSquares presentedClockObservationLaws
          presentedClockObservation presentedClockStreaming presentedClockPartitionClosure
          presentedClockMergeFibers list pair

(* A certificate's suffix is a common future of the two inverse images.
   Replay its inverse on the actual screenshot to reach the distinguishing cut. *)
Theorem psq_readback_point:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!x. x<n ==> f x<m) /\
  pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) t /\
  d<n /\ s<m ==>
  (pcmv_seen (psq_bits n m f)
    (pcr_eval (psq_chart (pcd_tables n m os ns)) (pcs_inverse u ++ t) (d*m+s)) <=>
   s = psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ u) d)
Proof
  strip_tac >>
  `pco_legal (GENLIST I (LENGTH os)) (pcs_inverse t ++ u) /\
   pco_legal (GENLIST I (LENGTH os)) (pcs_inverse u ++ t)`
   by (pure_rewrite_tac [pco_legal_def,EVERY_APPEND] >> metis_tac[pcs_inverse_legal,pco_legal_def]) >>
  `pcr_chart (GENLIST I n) (GENLIST I (LENGTH os)) (psq_chart ns) /\
   pcr_chart (GENLIST I m) (GENLIST I (LENGTH os)) (psq_chart os)` by metis_tac[psq_chart_valid] >>
  `psr_maps (GENLIST I n) (GENLIST I m) f /\
   MEM (d,s) (psr_roster (GENLIST I n) (GENLIST I m))` by simp[psr_maps_def] >>
  `psr_graph (pcr_carry (psq_chart os) (psq_chart ns) f
                    (pcs_inverse t ++ u) (pcs_inverse t ++ u)) (d,s) <=>
    psr_graph f (pcr_eval (psr_chart (psq_chart os) (psq_chart ns)) (pcs_inverse (pcs_inverse t ++ u)) (d,s))`
    by (irule psr_graph_pull >> metis_tac[]) >>
  pop_assum (mp_tac o PURE_REWRITE_RULE [pcs_inverse_append,pcs_inverse_inverse,psr_graph_def]) >>
  asm_simp_tac bool_ss [psq_word_bit,psd_image_def] >> metis_tac[]
QED

Theorem psq_separating_cell:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!x. x<n ==> f x<m) /\
  pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) v /\
  pco_legal (GENLIST I (LENGTH os)) t /\ d<n /\ s<m /\
  (pcmv_seen (psq_bits n m f) (pcr_eval (psq_chart (pcd_tables n m os ns)) (pcs_inverse u ++ t) (d*m+s)) <>
   pcmv_seen (psq_bits n m f) (pcr_eval (psq_chart (pcd_tables n m os ns)) (pcs_inverse v ++ t) (d*m+s))) ==>
  psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ u) d <>
  psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ v) d
Proof metis_tac[psq_readback_point]
QED
