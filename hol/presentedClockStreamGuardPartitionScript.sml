Theory presentedClockStreamGuardPartition
Ancestors presentedClockStreamRelators presentedClockStreamProduct presentedClockStreamGuards
          presentedClockStreaming presentedClockObservationSquares presentedClockObservationLaws
          presentedClockObservation presentedClockPartitionWordsComplete presentedClockPartitionWords
          presentedClockPartitionRows presentedClockPartition presentedClockPermutation
          presentedClockMergeSummary presentedClockMergeFibers presentedClockMergeReport list pair arithmetic

Definition psq_inverse_def:
  psq_inverse eqs = MAP (λ(u,v). (pcs_inverse u,pcs_inverse v)) eqs
End
Definition psq_wire_def:
  psq_wire eqs = MAP (λ(u,v). (MAP pcw_code (pcs_inverse u),MAP pcw_code (pcs_inverse v))) eqs
End
Theorem psq_decode[simp]:
  !eqs. pcw_relations (psq_wire eqs) = psq_inverse eqs
Proof
  Induct >- simp[psq_wire_def,pcw_relations_def,psq_inverse_def] >>
  gen_tac >> PairCases_on `h` >>
  fs[psq_wire_def,pcw_relations_def,psq_inverse_def,MAP_MAP_o,combinTheory.o_DEF]
QED

(* The partition identifies the two inverse images at every pivot and
   closes those pairs under arbitrary signed suffixes and equivalence. *)
Theorem psq_obeys:
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) eqs ==>
  (pcl_obeys ps ns (FST chart) (SND chart) (psq_inverse eqs) read <=>
   EVERY (λ(u,v). !w. pco_legal ns w ==> psr_agree ps chart read u v w) eqs)
Proof
  simp[EVERY_MEM,FORALL_PROD,pcl_obeys_def,pcl_head_def,psq_inverse_def,MEM_MAP,
       EXISTS_PROD,psr_agree_def,pcr_eval_def,pco_word_append,pcs_inverse_legal] >>
  metis_tac[pcs_inverse_legal]
QED

Theorem psq_graph_classes:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) eqs ==>
  (EVERY (λ(u,v). psr_guard ds ss ns old fresh f u v) eqs <=>
   pcl_obeys (psr_roster ds ss) ns (FST (psr_chart old fresh)) (SND (psr_chart old fresh))
      (psq_inverse eqs) (psr_graph f))
Proof
  strip_tac >> asm_simp_tac bool_ss [psq_obeys] >>
  fs[EVERY_MEM,FORALL_PROD] >> metis_tac[psr_guard_reads]
QED

Triviality psq_head_member:
  pco_wf ps ns pos neg eqs /\ pcl_head ps ns pos neg eqs x y ==>
  MEM x ps /\ MEM y ps
Proof rw[pcl_head_def] >> metis_tac[pco_word_append,pco_word_member]
QED
Triviality psq_on_roster:
  pco_wf ps ns pos neg eqs ==>
  (pcl_obeys ps ns pos neg eqs read <=>
   !x y. MEM x ps /\ MEM y ps /\ pco_related ps ns pos neg eqs x y ==> read x = read y)
Proof
  strip_tac >> eq_tac >- metis_tac[pcl_constant] >>
  rw[pcl_obeys_def] >> metis_tac[psq_head_member,pcl_head_cell,pcl_single]
QED

(* Successful native partition certificates identify exactly the least
   clock congruence. Strict graph visibility succeeds iff each such
   class has a single bit. All other section parameters are empty. *)
Theorem psq_strict_partition:
  pcp_words_check n tabs pairs reps cert /\ LENGTH bits = n /\ EVERY (λb:num. b <= 1) bits ==>
  ((?report. pcmv_service 2 0 reps bits [] = pcmv_report report) <=>
   pcl_obeys (GENLIST I n) (GENLIST I (LENGTH tabs)) (pcw_forward tabs) (pcw_backward tabs)
      (pcw_relations pairs) (pcmv_seen bits))
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `tables` |-> `tabs`, `pairs` |-> `pairs`,
                  `reps` |-> `reps`] (iffLR pcp_words_partition_complete)) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `pco_wf (GENLIST I n) (GENLIST I (LENGTH tabs)) (pcw_forward tabs) (pcw_backward tabs)
      (pcw_relations pairs)` by metis_tac[pcw_wellformed] >>
  `pcmv_valid 2 0 reps bits []` by simp[pcmv_valid_def,pcmv_labels_canonical] >>
  asm_simp_tac (srw_ss()) [pcmv_service_report,pcmv_mixed_none,psq_on_roster,
                             pcp_label_def,MEM_GENLIST] >>
  metis_tac[]
QED

Theorem psq_native_reads:
  pcp_words_check n tabs (psq_wire eqs) reps cert /\
  LENGTH bits = n /\ EVERY (λb:num. b <= 1) bits /\
  EVERY (λ(u,v). pco_legal (GENLIST I (LENGTH tabs)) u /\
                 pco_legal (GENLIST I (LENGTH tabs)) v) eqs ==>
  ((?report. pcmv_service 2 0 reps bits [] = pcmv_report report) <=>
   EVERY (λ(u,v). !t. pco_legal (GENLIST I (LENGTH tabs)) t ==>
     psr_agree (GENLIST I n) (pcw_forward tabs,pcw_backward tabs) (pcmv_seen bits) u v t) eqs)
Proof
  strip_tac >> drule_all psq_strict_partition >> simp[] >>
  disch_tac >> irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `(f,g)` (Q.GEN `chart` psq_obeys))) >>
  first_assum ACCEPT_TAC
QED
