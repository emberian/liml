Theory presentedClockObservationMemoryExecution
Ancestors presentedClockObservationClasses presentedClockStreamGuardNative
          presentedClockComparisonMemory presentedClockStreamGuards presentedClockDiagonal
          presentedClockMergeExecution presentedClockPartitionExecution
          presentedClockMergeSummary presentedClockMergeReport presentedClockPartition
          presentedClockPartitionClosure presentedClockPartitionWords list pair arithmetic

Definition pso_native_def:
  pso_native n ts reps cert <=>
    AppReturns (LIST_TYPE NUM (pcp_packet (n*n) (pcd_tables n n ts ts)
        (pso_wire (GENLIST I (LENGTH ts))) reps cert)) pcp_wire_v (LIST_TYPE NUM [1])
End

Definition pso_returns_def:
  pso_returns n reps read records <=>
    AppReturns (LIST_TYPE NUM (pcm_packet 1 0 reps (pso_bits n read) []))
      pcm_wire_v (LIST_TYPE NUM (pcmv_report records))
End

Theorem pso_native_checked:
  pso_native n ts reps cert <=> pso_checked n ts reps cert
Proof simp[pso_native_def,pcp_native_packet_accept,pso_checked_def]
QED

Theorem pso_native_report:
  pcw_actions n ts /\ pso_native n ts reps cert ==>
  (pso_returns n reps read records <=> records = pcmv_records 1 reps (pso_bits n read) [])
Proof
  strip_tac >> fs[pso_native_checked] >>
  `pcp_canonical reps /\ LENGTH reps = n*n` by metis_tac[pso_classes] >>
  simp[pso_returns_def,pcm_native_summary,pcmv_valid_def,pcmv_labels_canonical,pso_bits_valid]
QED

Theorem pso_native_key:
  pcw_actions n ts /\ pso_native n ts reps cert /\ pso_returns n reps read records /\ x<n ==>
  pso_name n reps records x =
    pcsk_rep (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts) read x
Proof metis_tac[pso_native_report,pso_native_checked,pso_name_exact]
QED

Theorem pso_native_pair:
  pcw_actions n ts /\ pso_native n ts reps cert /\ pso_returns n reps read records /\
  x<n /\ y<n ==>
  (pso_reports records (pcp_label reps (x*n+y)) <=>
   pcsb_indist (GENLIST I (LENGTH ts)) (psq_chart ts) read x y)
Proof metis_tac[pso_native_report,pso_native_checked,pso_report_reads]
QED

(* The orbit certificate depends only on the signed physical moves. Open
   two different reading methods or install another method in a later
   session: every reading gets a report from the same proven partition. *)
Theorem pso_register_readers:
  pcw_actions n ts ==>
  ?reps cert. pso_native n ts reps cert /\
    !read. ?records. pso_returns n reps read records /\
      !x. x<n ==> pso_name n reps records x =
        pcsk_rep (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts) read x
Proof metis_tac[pso_certificate_exists,pso_native_checked,pso_native_report,pso_native_key]
QED
