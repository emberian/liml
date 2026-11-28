Theory presentedClockObservationClasses
Ancestors presentedClockObservationOrbit presentedClockStreamGuardNative presentedClockComparisonMemory
          presentedClockStreamGuards presentedClockStreaming presentedClockObservation
          presentedClockDiagonal presentedClockPartitionWordsComplete presentedClockPartitionWords
          presentedClockPartitionRows presentedClockPartition presentedClockPartitionClosure presentedClockPermutation
          presentedClockMergeSummary presentedClockMergeReport presentedClockMergeFibers
          list pair arithmetic

Definition pso_wire_def:
  pso_wire ns = MAP (λ(u,v). (MAP pcw_code u,MAP pcw_code v)) (pso_relations ns)
End
Theorem pso_decode[simp]:
  pcw_relations (pso_wire ns) = pso_relations ns
Proof Induct_on `ns` >> fs[pso_wire_def,pso_relations_def,pcw_relations_def]
QED

Definition pso_bits_def:
  pso_bits n read = GENLIST (λz. if read (z DIV n) = read (z MOD n) then 1n else 0) (n*n)
End
Theorem pso_bits_valid[simp]:
  LENGTH (pso_bits n read) = n*n /\ EVERY (λb:num. b <= 1) (pso_bits n read)
Proof simp[pso_bits_def,EVERY_MEM,MEM_GENLIST] >> rpt strip_tac >>
  Cases_on `read (z DIV n) = read (z MOD n)` >> simp[]
QED
Triviality pso_observed:
  a<n /\ b<n ==> (pcmv_seen (pso_bits n read) (a*n+b) <=> read a = read b)
Proof
  strip_tac >> `a*n+b<n*n` by metis_tac[pcd_index_bound] >>
  asm_simp_tac bool_ss [pcmv_seen_def,pso_bits_def,LENGTH_GENLIST,EL_GENLIST,DIV_MULT,MOD_MULT] >>
  Cases_on `read a = read b` >> simp[]
QED

Definition pso_checked_def:
  pso_checked n ts reps rows =
    pcp_words_check (n*n) (pcd_tables n n ts ts)
      (pso_wire (GENLIST I (LENGTH ts))) reps rows
End

Theorem pso_classes:
  pcw_actions n ts /\ pso_checked n ts reps rows ==>
  pcp_canonical reps /\ LENGTH reps = n*n /\
  !p z. p<n*n /\ z<n*n ==>
    (EL p reps = EL z reps <=>
     pso_orbit (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts)) p z)
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `n*n`, `tables` |-> `pcd_tables n n ts ts`,
                  `pairs` |-> `pso_wire (GENLIST I (LENGTH (ts:num list list)))`, `reps` |-> `reps`]
          (iffLR pcp_words_partition_complete)) >>
  impl_tac >- metis_tac[pso_checked_def] >>
  pure_rewrite_tac[pcd_tables_length,pso_decode] >> strip_tac >>
  asm_rewrite_tac[] >>
  `pcr_chart (GENLIST I (n*n)) (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts))`
    by metis_tac[psq_chart_valid,pcd_tables_length] >>
  `!p z. p<n*n ==> (pco_related (GENLIST I (n*n)) (GENLIST I (LENGTH ts))
      (FST (psq_chart (pcd_tables n n ts ts))) (SND (psq_chart (pcd_tables n n ts ts)))
      (pso_relations (GENLIST I (LENGTH ts))) p z <=>
      pso_orbit (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts)) p z)`
    by (rpt strip_tac >> irule pso_partition_orbit >> asm_rewrite_tac[pcp_point]) >>
  pop_assum (mp_tac o SIMP_RULE bool_ss [psq_chart_def,FST,SND]) >>
  pure_rewrite_tac[psq_chart_def] >> metis_tac[]
QED

Theorem pso_pair_class:
  pcw_actions n ts /\ pso_checked n ts reps rows /\ x<n /\ y<n ==>
  (MEM z (pcmv_points reps (pcp_label reps (x*n+y))) <=>
   ?w. pco_legal (GENLIST I (LENGTH ts)) w /\
       z = pcr_eval (psq_chart ts) w x * n + pcr_eval (psq_chart ts) w y)
Proof
  strip_tac >>
  `pcp_canonical reps /\ LENGTH reps = n*n` by metis_tac[pso_classes] >>
  `x*n+y<n*n` by metis_tac[pcd_index_bound] >>
  asm_simp_tac bool_ss [pcmv_points_mem,pcp_label_def] >> eq_tac
  >- (strip_tac >> full_simp_tac bool_ss [] >>
      `pso_orbit (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts)) (x*n+y) z`
        by metis_tac[pso_classes] >>
      qpat_x_assum `pso_orbit _ _ _ _` (strip_assume_tac o REWRITE_RULE[pso_orbit_def]) >>
      qexists_tac `w` >> asm_simp_tac bool_ss [] >> full_simp_tac bool_ss [psq_chart_def] >>
      metis_tac[pcd_eval]) >>
  strip_tac >> qpat_x_assum `z = _` SUBST_ALL_TAC >>
  `pcr_eval (psq_chart ts) w x < n /\ pcr_eval (psq_chart ts) w y < n`
    by metis_tac[psq_word_bound] >>
  `pcr_eval (psq_chart ts) w x * n + pcr_eval (psq_chart ts) w y < n*n`
    by metis_tac[pcd_index_bound] >> asm_simp_tac bool_ss [] >>
  `pcr_eval (psq_chart (pcd_tables n n ts ts)) w (x*n+y) =
    pcr_eval (psq_chart ts) w x * n + pcr_eval (psq_chart ts) w y`
    by (pure_rewrite_tac[psq_chart_def] >> irule pcd_eval >> asm_rewrite_tac[]) >>
  `pso_orbit (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts)) (x*n+y)
      (pcr_eval (psq_chart ts) w x * n + pcr_eval (psq_chart ts) w y)`
    by (pure_rewrite_tac[pso_orbit_def] >> qexists_tac `w` >> asm_rewrite_tac[]) >>
  metis_tac[pso_classes]
QED

Theorem pso_selected:
  pcw_actions n ts /\ pso_checked n ts reps rows /\ x<n /\ y<n ==>
  (pcmv_selection 1
     (pcmv_visible (pso_bits n read) (pcmv_points reps (pcp_label reps (x*n+y))))
     (pcmv_hidden (pso_bits n read) (pcmv_points reps (pcp_label reps (x*n+y)))) = SOME T <=>
   pcsb_indist (GENLIST I (LENGTH ts)) (psq_chart ts) read x y)
Proof
  strip_tac >>
  `!z. MEM z (pcmv_points reps (pcp_label reps (x*n+y))) <=>
     ?w. pco_legal (GENLIST I (LENGTH ts)) w /\
         z = pcr_eval (psq_chart ts) w x*n + pcr_eval (psq_chart ts) w y`
     by metis_tac[pso_pair_class] >>
  asm_simp_tac bool_ss [pcmv_all_exact,optionTheory.SOME_11,EVERY_MEM,PULL_EXISTS,pcsb_indist_def] >>
  metis_tac[pso_observed,psq_word_bound]
QED

Definition pso_reports_def:
  pso_reports records c <=> ?seen count tag paid. MEM (c,seen,count,1n,tag,paid) records
End

Triviality pso_on_record:
  MEM c (pcmv_groups reps) ==>
  (pso_reports (pcmv_records 1 reps bits []) c <=>
   pcmv_selection 1 (pcmv_visible bits (pcmv_points reps c))
                    (pcmv_hidden bits (pcmv_points reps c)) = SOME T)
Proof simp[pso_reports_def,pcmv_records_class,pcmv_record_def,LET_THM,PULL_EXISTS] >>
  rw[] >> simp[] >> metis_tac[]
QED

Theorem pso_report_reads:
  pcw_actions n ts /\ pso_checked n ts reps rows /\ x<n /\ y<n ==>
  (pso_reports (pcmv_records 1 reps (pso_bits n read) []) (pcp_label reps (x*n+y)) <=>
   pcsb_indist (GENLIST I (LENGTH ts)) (psq_chart ts) read x y)
Proof
  strip_tac >> `x*n+y < LENGTH reps` by metis_tac[pso_classes,pcd_index_bound] >>
  `MEM (pcp_label reps (x*n+y)) (pcmv_groups reps)` by metis_tac[pso_classes,pcmv_cover] >>
  asm_simp_tac bool_ss [pso_on_record] >> metis_tac[pso_selected]
QED

(* The host scans the roster in the same order as the HOL canonicalizer.
   Every diagonal point qualifies, so an in-range scan has a witness. *)
Definition pso_name_def:
  pso_name n reps records x =
    case FIND (λz. pso_reports records (pcp_label reps (x*n+z))) (GENLIST I n) of
      NONE => x | SOME z => z
End

Triviality pso_find_equal:
  !ls. (!z. MEM z ls ==> (p z <=> q z)) ==> FIND p ls = FIND q ls
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem pso_name_exact:
  pcw_actions n ts /\ pso_checked n ts reps rows /\ x<n ==>
  pso_name n reps (pcmv_records 1 reps (pso_bits n read) []) x =
    pcsk_rep (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts) read x
Proof
  strip_tac >> pure_rewrite_tac[pso_name_def,pcsk_rep_def] >>
  `FIND (λz. pso_reports (pcmv_records 1 reps (pso_bits n read) []) (pcp_label reps (x*n+z)))
       (GENLIST I n) = FIND (pcsk_same (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts) read x)
       (GENLIST I n)` by
    (irule pso_find_equal >> rpt strip_tac >>
     `z<n` by fs[pcp_point] >>
     `pcr_chart (GENLIST I n) (GENLIST I (LENGTH ts)) (psq_chart ts)` by metis_tac[psq_chart_valid] >>
     asm_simp_tac bool_ss [pcp_point,pcsk_same_exact] >> metis_tac[pso_report_reads]) >>
  asm_rewrite_tac[]
QED

Theorem pso_legal:
  pcw_legal k (pso_wire (GENLIST I k))
Proof
  simp[pcw_legal_exact,pso_decode,pso_relations_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,
       MEM_GENLIST,pco_legal_def] >> rpt strip_tac >> gvs[]
QED

Theorem pso_certificate_exists:
  pcw_actions n ts ==> ?reps rows. pso_checked n ts reps rows
Proof
  strip_tac >>
  `pcw_actions (n*n) (pcd_tables n n ts ts)` by metis_tac[pcd_tables_actions] >>
  `pcw_legal (LENGTH (pcd_tables n n ts ts)) (pso_wire (GENLIST I (LENGTH ts)))`
     by simp[pso_legal] >>
  metis_tac[pcp_words_certificate_exists,pso_checked_def]
QED
