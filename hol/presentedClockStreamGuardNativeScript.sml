Theory presentedClockStreamGuardNative
Ancestors presentedClockStreamGuardPartition presentedClockStreamRelators presentedClockStreamProduct
          presentedClockDiagonal presentedClockStreaming presentedClockObservationSquares
          presentedClockPermutation presentedClockObservation presentedClockMergeFibers
          presentedClockMergeReport presentedClockPartitionClosure list pair arithmetic

Definition psq_chart_def:
  psq_chart tabs = (pcw_forward tabs,pcw_backward tabs)
End
Definition psq_bits_def:
  psq_bits n m f = GENLIST (λz. if z MOD m = f (z DIV m) then 1n else 0n) (n*m)
End
Theorem psq_bits_length[simp]:
  LENGTH (psq_bits n m f) = n*m
Proof simp[psq_bits_def]
QED
Theorem psq_bits_valid[simp]:
  EVERY (λb:num. b <= 1) (psq_bits n m f)
Proof simp[psq_bits_def,EVERY_MEM,MEM_GENLIST] >> rw[] >> simp[]
QED
Theorem psq_bit:
  d<n /\ s<m ==> (pcmv_seen (psq_bits n m f) (d*m+s) <=> s=f d)
Proof
  strip_tac >> `d*m+s < n*m` by metis_tac[pcd_index_bound] >>
  asm_simp_tac (srw_ss()) [pcmv_seen_def,psq_bits_def,EL_GENLIST] >>
  asm_simp_tac bool_ss [DIV_MULT,MOD_MULT] >> rw[] >> simp[]
QED
Theorem psq_chart_valid:
  pcw_actions n ts ==> pcr_chart (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts)
Proof simp[psq_chart_def,pcd_chart_wf]
QED
Theorem psq_word_bound:
  pcw_actions n ts /\ pco_legal (GENLIST I (LENGTH ts)) w /\ x<n ==>
  pcr_eval (psq_chart ts) w x < n
Proof
  strip_tac >> `MEM x (GENLIST I n)` by simp[MEM_GENLIST] >>
  `MEM (pcr_eval (psq_chart ts) w x) (GENLIST I n)` by metis_tac[psq_chart_valid,pcr_members] >>
  fs[MEM_GENLIST]
QED
Theorem psq_word_bit:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\
  pco_legal (GENLIST I (LENGTH os)) w /\ d < n /\ s < m ==>
  (pcmv_seen (psq_bits n m f) (pcr_eval (psq_chart (pcd_tables n m os ns)) w (d*m+s)) <=>
   psr_graph f (pcr_eval (psr_chart (psq_chart os) (psq_chart ns)) w (d,s)))
Proof
  strip_tac >>
  `pcr_eval (psq_chart ns) w d < n /\ pcr_eval (psq_chart os) w s < m`
    by metis_tac[psq_word_bound] >>
  full_simp_tac bool_ss [psq_chart_def] >>
  asm_simp_tac bool_ss [psr_eval,psr_graph_def,pcd_eval,psq_bit]
QED

Triviality psq_agree_word:
  psr_agree ps chart read u v t <=>
    !z. MEM z ps ==> read (pcr_eval chart (pcs_inverse u ++ t) z) =
                     read (pcr_eval chart (pcs_inverse v ++ t) z)
Proof simp[psr_agree_def,pcr_eval_def,pco_word_append]
QED
Triviality psq_roster_transfer:
  (!d s. d<n /\ s<m ==> (P (d*m+s) <=> Q (d,s))) ==>
  ((!z. MEM z (GENLIST I (n*m)) ==> P z) <=>
   !z. MEM z (psr_roster (GENLIST I n) (GENLIST I m)) ==> Q z)
Proof
  strip_tac >> eq_tac >> strip_tac >> gen_tac >> strip_tac
  >- (PairCases_on `z` >> full_simp_tac bool_ss [psr_roster_member,pcp_point] >> metis_tac[pcd_index_bound]) >>
  full_simp_tac bool_ss [pcp_point] >> drule pcd_split >> disch_then (qx_choose_then `d` (qx_choose_then `s` strip_assume_tac)) >>
  `MEM (d,s) (psr_roster (GENLIST I n) (GENLIST I m))` by simp[] >> metis_tac[]
QED
Theorem psq_flat_agree:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\
  pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) v /\
  pco_legal (GENLIST I (LENGTH os)) t ==>
  (psr_agree (GENLIST I (n*m)) (psq_chart (pcd_tables n m os ns)) (pcmv_seen (psq_bits n m f)) u v t <=>
   psr_agree (psr_roster (GENLIST I n) (GENLIST I m)) (psr_chart (psq_chart os) (psq_chart ns))
      (psr_graph f) u v t)
Proof
  strip_tac >>
  `!w. pco_legal (GENLIST I (LENGTH os)) w ==>
       pco_legal (GENLIST I (LENGTH os)) (pcs_inverse w ++ t)`
    by (rpt strip_tac >> rewrite_tac[pco_legal_def,EVERY_APPEND] >>
        metis_tac[pco_legal_def,pcs_inverse_legal]) >>
  `!w d s. pco_legal (GENLIST I (LENGTH os)) w /\ d<n /\ s<m ==>
     (pcmv_seen (psq_bits n m f) (pcr_eval (psq_chart (pcd_tables n m os ns)) w (d*m+s)) <=>
      psr_graph f (pcr_eval (psr_chart (psq_chart os) (psq_chart ns)) w (d,s)))`
    by metis_tac[psq_word_bit] >>
  pure_rewrite_tac [psq_agree_word] >> ho_match_mp_tac psq_roster_transfer >> metis_tac[]
QED

(* Read the two actual packets handed to the partition and strict-frustum workers.
   Their shared roster index is d*m+s, and a public generator moves both components. *)
Theorem psq_checked_guards:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\
  EVERY (λ(u,v). pco_legal (GENLIST I (LENGTH os)) u /\ pco_legal (GENLIST I (LENGTH os)) v) eqs /\
  pcp_words_check (n*m) (pcd_tables n m os ns) (psq_wire eqs) reps cert ==>
  ((?report. pcmv_service 2 0 reps (psq_bits n m f) [] = pcmv_report report) <=>
   EVERY (λ(u,v). psr_guard (GENLIST I n) (GENLIST I m) (GENLIST I (LENGTH os))
                           (psq_chart os) (psq_chart ns) f u v) eqs)
Proof
  strip_tac >>
  `pcr_chart (GENLIST I n) (GENLIST I (LENGTH os)) (psq_chart ns) /\
   pcr_chart (GENLIST I m) (GENLIST I (LENGTH os)) (psq_chart os)` by metis_tac[psq_chart_valid] >>
  drule (GEN_ALL psq_native_reads) >> disch_then (qspec_then `psq_bits n m f` mp_tac) >>
  pure_rewrite_tac [pcd_tables_length,psq_bits_valid,psq_bits_length,GSYM psq_chart_def] >>
  impl_tac >- metis_tac[] >> disch_then SUBST1_TAC >>
  full_simp_tac bool_ss [EVERY_MEM,FORALL_PROD,UNCURRY_DEF] >> metis_tac[psr_guard_reads,psq_flat_agree]
QED
