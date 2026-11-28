Theory sectionInterfaceRelease
Ancestors sectionInterfaceSparse sectionViewWire sectionDisclosureObservations sectionDisclosure
  sectionDisclosureInterface sectionDisclosureDialogue list rich_list alist option pair arithmetic combin

(* A seal explicitly grants enumeration of the ordered roster and all
   open sparse entries, in addition to the installed point-query methods.
   The envelope fixes the immediate donor, format version and method mask. *)
Definition sic_can_seal_def:
  sic_can_seal portable methods <=> portable /\ MEM 0n methods /\ MEM 1 methods
End
Definition sic_row_def:
  sic_row methods (SDRow value origin steps) =
    SDRow (if MEM 2 methods then value else 0)
          (if MEM 3 methods then origin else NONE)
          (if MEM 4 methods then sis_sort steps else [])
End
Definition sic_release_def:
  sic_release methods (rows:(num#sd_row)list) =
    MAP (λentry. (FST entry,sic_row methods (SND entry))) rows
End
Theorem sic_labels:
  sd_labels (sic_release methods rows) = sd_labels rows
Proof simp[sic_release_def,sd_labels_def,MAP_MAP_o,o_DEF,MAP_EQ_f]
QED

Theorem sic_at:
  !rows. sd_at (sic_release methods rows) a = sic_row methods (sd_at rows a)
Proof
  Induct >- simp[sic_release_def,sd_at_def,ALOOKUP_def,sic_row_def,sis_sort_def,sortingTheory.QSORT_DEF] >>
  gen_tac >> PairCases_on `h` >> Cases_on `h0 = a` >>
  fs[sic_release_def,sd_at_def,ALOOKUP_def]
QED

Triviality sic_bound:
  ALL_DISTINCT (sd_labels rows) /\ MEM (a,r) rows ==> sd_at rows a = r
Proof
  strip_tac >>
  `ALOOKUP rows a = SOME r` by (irule ALOOKUP_ALL_DISTINCT_MEM >> fs[sd_labels_def]) >>
  simp[sd_at_def]
QED

Triviality sic_keys_at:
  svw_wf rows ==> ALL_DISTINCT (MAP FST (sd_paths (sd_at rows a)))
Proof
  simp[svw_wf_def,EVERY_MEM,sd_at_def] >> strip_tac >>
  Cases_on `ALOOKUP rows a` >> simp[sd_paths_def] >> metis_tac[ALOOKUP_MEM,SND]
QED

Triviality sic_row_exact:
  ALL_DISTINCT (MAP FST (sd_paths x)) /\ ALL_DISTINCT (MAP FST (sd_paths y)) ==>
  (sic_row methods x = sic_row methods y <=>
   (MEM 2 methods ==> sd_value x = sd_value y) /\
   (MEM 3 methods ==> sd_origin x = sd_origin y) /\
   (MEM 4 methods ==> !i. ALOOKUP (sd_paths x) i = ALOOKUP (sd_paths y) i))
Proof
  Cases_on `x` >> Cases_on `y` >> simp[sd_paths_def,sd_value_def,sd_origin_def,sic_row_def] >>
  Cases_on `MEM 2 methods` >> Cases_on `MEM 3 methods` >> Cases_on `MEM 4 methods` >>
  simp[sis_sort_exact]
QED

Theorem sic_reconstruct:
  ALL_DISTINCT (sd_labels rows) ==>
  sic_release methods rows = MAP (λa. (a,sic_row methods (sd_at rows a))) (sd_labels rows)
Proof
  simp[sic_release_def,sd_labels_def,MAP_MAP_o,o_DEF,MAP_EQ_f,FORALL_PROD] >>
  metis_tac[sic_bound,sd_labels_def]
QED

Theorem sic_export_fields:
  svw_wf left /\ svw_wf right /\ MEM 0 methods ==>
  (sic_release methods left = sic_release methods right <=> sdo_fields methods left right)
Proof
  strip_tac >>
  `!a. sic_row methods (sd_at left a) = sic_row methods (sd_at right a) <=>
    (MEM 2 methods ==> sd_value (sd_at left a) = sd_value (sd_at right a)) /\
    (MEM 3 methods ==> sd_origin (sd_at left a) = sd_origin (sd_at right a)) /\
    (MEM 4 methods ==> !i. ALOOKUP (sd_paths (sd_at left a)) i =
                           ALOOKUP (sd_paths (sd_at right a)) i)`
    by (gen_tac >> irule sic_row_exact >> metis_tac[sic_keys_at]) >>
  simp[sdo_fields_def] >> eq_tac
  >- (strip_tac >> `sd_labels left = sd_labels right` by metis_tac[sic_labels] >>
      `!a. sic_row methods (sd_at left a) = sic_row methods (sd_at right a)`
        by metis_tac[sic_at] >> simp[] >> metis_tac[]) >>
  strip_tac >>
  `ALL_DISTINCT (sd_labels left) /\ ALL_DISTINCT (sd_labels right)`
    by fs[svw_wf_def,sd_labels_def] >>
  `!a. sic_row methods (sd_at left a) = sic_row methods (sd_at right a)` by metis_tac[] >>
  simp[sic_reconstruct]
QED

Theorem sic_export_exact:
  sic_can_seal portable methods /\ svw_wf left /\ svw_wf right ==>
  (sic_release methods left = sic_release methods right <=>
    !q. sdi_installed methods q ==> sd_read left q = sd_read right q)
Proof simp[sic_can_seal_def,sdo_reads_exact] >> metis_tac[sic_export_fields]
QED

Theorem sic_export_dialogue:
  sic_can_seal portable methods /\ svw_wf left /\ svw_wf right ==>
  (sic_release methods left = sic_release methods right <=>
    !choose fuel. sdd_allowed (sdi_installed methods) choose ==>
      sdd_play fuel (sdi_installed methods) (sdi_reply world root tag left) choose [] =
      sdd_play fuel (sdi_installed methods) (sdi_reply world root tag right) choose [])
Proof pure_rewrite_tac[GSYM sdi_adaptive_exact] >> metis_tac[sic_export_exact]
QED

Theorem sic_release_wf:
  svw_wf rows ==> svw_wf (sic_release methods rows)
Proof
  simp[svw_wf_def,GSYM sd_labels_def,sic_labels] >>
  simp[sic_release_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD] >>
  strip_tac >> gen_tac >> Cases >>
  simp[sic_row_def,sd_paths_def,sd_value_def] >>
  Cases_on `MEM 2 methods` >> Cases_on `MEM 4 methods` >> simp[] >>
  metis_tac[sd_value_def,sd_paths_def,sis_keys]
QED

Theorem sic_release_ext:
  (!m. MEM m methods <=> MEM m other) ==> sic_release methods rows = sic_release other rows
Proof simp[sic_release_def,MAP_EQ_f,FORALL_PROD] >> strip_tac >> gen_tac >> Cases >> simp[sic_row_def]
QED

Triviality sic_sort_nil:
  sis_sort [] = []
Proof simp[sis_sort_def,sortingTheory.QSORT_DEF]
QED

Theorem sic_release_inter:
  svw_wf rows ==>
  sic_release next (sic_release prior rows) = sic_release (FILTER (λm. MEM m next) prior) rows
Proof
  simp[svw_wf_def,EVERY_MEM,sic_release_def,MAP_MAP_o,o_DEF,MAP_EQ_f,FORALL_PROD] >>
  strip_tac >> gen_tac >> Cases >>
  simp[sic_row_def,MEM_FILTER] >> strip_tac >>
  Cases_on `MEM 2 prior` >> Cases_on `MEM 2 next` >>
  Cases_on `MEM 3 prior` >> Cases_on `MEM 3 next` >>
  Cases_on `MEM 4 prior` >> Cases_on `MEM 4 next` >>
  simp[sic_sort_nil] >>
  metis_tac[sis_sort_idem,sd_paths_def]
QED
