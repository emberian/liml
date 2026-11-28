Theory presentedClockStreamGuardRejection
Ancestors presentedClockStreamGuardRefutation presentedClockStreamGuardNative
          presentedClockStreamGuardPartition presentedClockStreamProduct presentedClockStreamRelators presentedClockStreamPresentation
          presentedClockStreaming presentedClockDiagonal presentedClockObservationSquares
          presentedClockObservationLaws presentedClockObservation presentedClockPartition
          presentedClockPartitionWordsComplete presentedClockPartitionWords presentedClockPartitionClosure
          presentedClockPermutation presentedClockMergeSummary presentedClockMergeFibers list pair arithmetic

Definition psq_path_def:
  psq_path n m os ns eqs x cells y <=>
    pco_check (GENLIST I (n*m)) (GENLIST I (LENGTH os))
      (pcw_forward (pcd_tables n m os ns)) (pcw_backward (pcd_tables n m os ns))
      (psq_inverse eqs) x cells = SOME y
End
Definition psq_counterexample_def:
  psq_counterexample n m os ns f eqs (PCOStep i pivot t rev) <=>
    i < LENGTH eqs /\ pco_legal (GENLIST I (LENGTH os)) t /\
    ?d s u v. d<n /\ s<m /\ pivot=d*m+s /\ EL i eqs=(u,v) /\
     ((s = psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ u) d) <>
      (s = psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ v) d))
End

Theorem psq_inverse_el:
  i < LENGTH eqs /\ EL i eqs = (u,v) ==>
  EL i (psq_inverse eqs) = (pcs_inverse u,pcs_inverse v)
Proof simp[psq_inverse_def,EL_MAP]
QED

Triviality psq_cell_data:
  pco_endpoints (GENLIST I k) names pos neg (psq_inverse eqs)
    (PCOStep i pivot t rev) = SOME (x,y) /\ read x <> read y ==>
  i < LENGTH eqs /\ pivot < k /\ pco_legal names t /\
  ?u v. EL i eqs=(u,v) /\ pco_legal names u /\ pco_legal names v /\
     read (pco_word pos neg (pcs_inverse u ++ t) pivot) <>
     read (pco_word pos neg (pcs_inverse v ++ t) pivot)
Proof
  strip_tac >>
  `i < LENGTH eqs /\ pivot < k /\ pco_legal names t`
     by (qpat_x_assum `pco_endpoints _ _ _ _ _ _ = _` mp_tac >>
       simp[pco_endpoints_def,psq_inverse_def] >> rw[] >> fs[]) >>
  asm_rewrite_tac[] >>
  Cases_on `EL i eqs` >> qexistsl_tac [`q`,`r`] >>
  `EL i (psq_inverse eqs) = (pcs_inverse q,pcs_inverse r)` by metis_tac[psq_inverse_el] >>
  `LENGTH (psq_inverse eqs) = LENGTH eqs` by simp[psq_inverse_def] >>
  qpat_x_assum `pco_endpoints _ _ _ _ _ _ = _` mp_tac >>
  asm_simp_tac (srw_ss()) [pco_endpoints_def,LET_THM,pcs_inverse_legal] >>
  rpt IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Triviality psq_row_eval:
  pco_word (pcw_forward ts) (pcw_backward ts) w z = pcr_eval (psq_chart ts) w z
Proof simp[psq_chart_def,pcr_eval_def]
QED
Theorem psq_replay_cell:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!d. d<n ==> f d<m) /\
  pco_endpoints (GENLIST I (n*m)) (GENLIST I (LENGTH os))
    (pcw_forward (pcd_tables n m os ns)) (pcw_backward (pcd_tables n m os ns))
    (psq_inverse eqs) cell = SOME (x,y) /\
  pcmv_seen (psq_bits n m f) x <> pcmv_seen (psq_bits n m f) y ==>
  psq_counterexample n m os ns f eqs cell
Proof
  Cases_on `cell` >> rename1 `PCOStep i pivot t rev` >>
  strip_tac >> drule_all psq_cell_data >> strip_tac >>
  `?d s. d < n /\ s < m /\ pivot = d*m+s` by metis_tac[pcd_split] >>
  asm_simp_tac bool_ss [psq_counterexample_def] >>
  qexistsl_tac [`d`,`s`,`u`,`v`] >> asm_rewrite_tac[] >>
  rule_assum_tac (PURE_REWRITE_RULE [psq_row_eval]) >> metis_tac[psq_readback_point]
QED

Theorem psq_split_paths:
  pcp_words_check k ts pairs reps cert /\ pcmv_service 2 0 reps bits [] = [2;c;x;y] ==>
  pco_related (GENLIST I k) (GENLIST I (LENGTH ts)) (pcw_forward ts) (pcw_backward ts)
      (pcw_relations pairs) x y /\ pcmv_seen bits x /\ ~pcmv_seen bits y
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `k`, `tables` |-> `ts`, `pairs` |-> `pairs`,
                  `reps` |-> `reps`] (iffLR pcp_words_partition_complete)) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `pcmv_service _ _ _ _ _ = _` (strip_assume_tac o REWRITE_RULE [pcmv_strict_failure]) >>
  drule pcmv_mixed_witness >> simp[pcp_label_def] >> metis_tac[]
QED

(* A reported split admits an explanation. Every checked explanation between
   those two physical points has a cell giving a chronological counterexample. *)
Theorem psq_replay_all_paths:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!d. d<n ==> f d<m) /\
  pcp_words_check (n*m) (pcd_tables n m os ns) (psq_wire eqs) reps cert /\
  pcmv_service 2 0 reps (psq_bits n m f) [] = [2;c;x;y] ==>
  (?cells. psq_path n m os ns eqs x cells y) /\
  !cells. psq_path n m os ns eqs x cells y ==> EXISTS (psq_counterexample n m os ns f eqs) cells
Proof
  strip_tac >> drule_all psq_split_paths >>
  pure_rewrite_tac [pcd_tables_length,psq_decode,pco_related_def,psq_path_def] >> strip_tac >>
  conj_tac >- metis_tac[] >> qx_gen_tac `chain` >> disch_tac >> pure_rewrite_tac [EXISTS_MEM] >>
  `?cell a b. MEM cell chain /\
    pco_endpoints (GENLIST I (n*m)) (GENLIST I (LENGTH os)) (pcw_forward (pcd_tables n m os ns))
      (pcw_backward (pcd_tables n m os ns)) (psq_inverse eqs) cell = SOME (a,b) /\
    pcmv_seen (psq_bits n m f) a <> pcmv_seen (psq_bits n m f) b`
    by (irule pcl_break_in_chain >> metis_tac[]) >>
  qexists_tac `cell` >> asm_rewrite_tac[] >> irule psq_replay_cell >> metis_tac[]
QED

Theorem psq_report_fields:
  psq_counterexample n m os ns f eqs (PCOStep i pivot t rev) ==>
  i < LENGTH eqs /\ pivot DIV m < n /\ pivot MOD m < m /\ pco_legal (GENLIST I (LENGTH os)) (pcs_inverse t) /\
  psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ FST (EL i eqs)) (pivot DIV m) <>
  psd_image (psq_chart os) (psq_chart ns) f (pcs_inverse t ++ SND (EL i eqs)) (pivot DIV m)
Proof pure_rewrite_tac [psq_counterexample_def] >> strip_tac >>
  asm_simp_tac bool_ss [pcd_decode,FST,SND,pcs_inverse_legal] >> metis_tac[]
QED

Triviality psq_reporting_total:
  pcp_words_check k ts pairs reps cert /\ LENGTH bits = k /\ EVERY (λb:num. b <= 1) bits ==>
  ((?c x y. pcmv_service 2 0 reps bits [] = [2;c;x;y]) <=>
   ~?report. pcmv_service 2 0 reps bits [] = pcmv_report report)
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `k`, `tables` |-> `ts`, `pairs` |-> `pairs`,
                  `reps` |-> `reps`] (iffLR pcp_words_partition_complete)) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `pcmv_valid 2 0 reps bits []` by simp[pcmv_valid_def,pcmv_labels_canonical] >>
  simp[pcmv_strict_failure,pcmv_service_report] >>
  Cases_on `pcmv_mixed bits reps` >> simp[] >> PairCases_on `x` >> simp[]
QED

Triviality psq_row_refutation:
  pcr_chart (GENLIST I n) names fresh /\ pcr_chart ss names old /\ psr_maps (GENLIST I n) ss f /\
  pco_legal names u /\ pco_legal names v ==>
  (~psr_guard (GENLIST I n) ss names old fresh f u v <=>
   ?w d. pco_legal names w /\ d<n /\ psd_image old fresh f (w++u) d <> psd_image old fresh f (w++v) d)
Proof
  strip_tac >> pure_rewrite_tac [GSYM pcp_point,psd_image_def] >>
  irule psr_guard_refuted >> asm_rewrite_tac[]
QED
Theorem psq_complete_rejection:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\ (!d. d<n ==> f d<m) /\
  EVERY (λ(u,v). pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) v) eqs /\
  pcp_words_check (n*m) (pcd_tables n m os ns) (psq_wire eqs) reps cert ==>
  ((?c x y. pcmv_service 2 0 reps (psq_bits n m f) [] = [2;c;x;y]) <=>
   ?u v w d. MEM (u,v) eqs /\ pco_legal (GENLIST I (LENGTH os)) w /\ d<n /\
     psd_image (psq_chart os) (psq_chart ns) f (w++u) d <>
     psd_image (psq_chart os) (psq_chart ns) f (w++v) d)
Proof
  strip_tac >>
  `pcr_chart (GENLIST I n) (GENLIST I (LENGTH os)) (psq_chart ns) /\
   pcr_chart (GENLIST I m) (GENLIST I (LENGTH os)) (psq_chart os)` by metis_tac[psq_chart_valid] >>
  `psr_maps (GENLIST I n) (GENLIST I m) f` by simp[psr_maps_def] >>
  `LENGTH (psq_bits n m f) = n*m /\ EVERY (λb:num. b<=1) (psq_bits n m f)` by simp[] >>
  drule_all psq_reporting_total >> disch_then SUBST1_TAC >>
  drule_all psq_checked_guards >> disch_then (qspec_then `f` SUBST1_TAC) >>
  pure_rewrite_tac [EVERY_MEM,FORALL_PROD,UNCURRY_DEF,FST,SND] >>
  `!u v. MEM (u,v) eqs ==>
    (~psr_guard (GENLIST I n) (GENLIST I m) (GENLIST I (LENGTH os)) (psq_chart os) (psq_chart ns) f u v <=>
     ?w d. pco_legal (GENLIST I (LENGTH os)) w /\ d<n /\
       psd_image (psq_chart os) (psq_chart ns) f (w++u) d <> psd_image (psq_chart os) (psq_chart ns) f (w++v) d)`
    by (rpt strip_tac >> irule psq_row_refutation >>
      full_simp_tac bool_ss [EVERY_MEM,FORALL_PROD,UNCURRY_DEF,FST,SND] >> metis_tac[]) >>
  simp_tac (srw_ss()) [FORALL_PROD,EXISTS_PROD] >> metis_tac[]
QED
