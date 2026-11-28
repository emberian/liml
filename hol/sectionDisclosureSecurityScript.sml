Theory sectionDisclosureSecurity
Ancestors sectionDisclosureObservations sectionDisclosureOrder sectionDisclosureInterface
  sectionDisclosureGrant sectionDisclosureDialogue sectionDisclosureProbe sectionDisclosure
  sectionDisclosureBit list rich_list alist option pair arithmetic

(* Which private facts may two snapshots vary? This predicate mentions
   no answer table. The effective reading is a set of Boolean signs; an
   origin grant is one presence test; a route grant tests one offset.
   Installing only part of the interface removes the corresponding tests. *)
Definition sds_tests_def:
  sds_tests methods left lp right rp (SDGrant name point reading origin hops) <=>
    (MEM 2 methods ==> sdc_bit reading (left point) = sdc_bit reading (right point)) /\
    (MEM 3 methods ==> !tok label. origin = SOME (tok,label) ==>
       (sdc_holds (left point) tok <=> sdc_holds (right point) tok)) /\
    (MEM 4 methods ==> !tok off idx label. MEM (SDGrantHop tok off idx label) hops ==>
       (sdc_openable (left point) lp tok off <=> sdc_openable (right point) rp tok off))
End

Definition sds_row_def:
  sds_row methods x y <=>
    (MEM 2 methods ==> sd_value x = sd_value y) /\
    (MEM 3 methods ==> sd_origin x = sd_origin y) /\
    (MEM 4 methods ==> !i. ALOOKUP (sd_paths x) i = ALOOKUP (sd_paths y) i)
End

Triviality sds_handle:
  sdc_handle c grant = sdc_handle d grant <=>
    !tok label. grant = SOME (tok,label) ==> (sdc_holds c tok <=> sdc_holds d tok)
Proof Cases_on `grant` >> simp[sdc_handle_def] >> PairCases_on `x` >>
  Cases_on `sdc_holds c x0` >> Cases_on `sdc_holds d x0` >> simp[]
QED

Triviality sds_paths:
  ALL_DISTINCT (MAP sdo_index hops) ==>
  ((!i. ALOOKUP (mapPartial (sdc_path c lp) hops) i =
        ALOOKUP (mapPartial (sdc_path d rp) hops) i) <=>
   (!tok off idx label. MEM (SDGrantHop tok off idx label) hops ==>
         (sdc_openable c lp tok off <=> sdc_openable d rp tok off)))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `ALOOKUP (mapPartial (sdc_path c lp) hops) idx =
         if sdc_openable c lp tok off then SOME label else NONE`
          by (irule sdo_granted_step >> simp[]) >>
      `ALOOKUP (mapPartial (sdc_path d rp) hops) idx =
         if sdc_openable d rp tok off then SOME label else NONE`
          by (irule sdo_granted_step >> simp[]) >>
      qpat_x_assum `!i. _` (qspec_then `idx` mp_tac) >> asm_rewrite_tac[] >>
      Cases_on `sdc_openable c lp tok off` >> Cases_on `sdc_openable d rp tok off` >> simp[]) >>
  strip_tac >>
  `mapPartial (sdc_path c lp) hops = mapPartial (sdc_path d rp) hops` by
    (irule sdc_map_partial_eq >> Cases >> simp[sdc_path_def] >> metis_tac[]) >>
  simp[]
QED

Triviality sds_grant:
  sdo_grant_keys g ==>
   (sds_row methods (SND (sdc_emit left lp g)) (SND (sdc_emit right rp g)) <=>
    sds_tests methods left lp right rp g)
Proof
  Cases_on `g` >> simp[sds_tests_def,sds_row_def,sdc_emit_def,sdo_grant_keys_def,
                      sd_value_def,sd_origin_def,sd_paths_def,sds_handle] >>
  metis_tac[sds_paths]
QED

Triviality sds_fields:
  sd_labels l = sd_labels r ==>
   (sdo_fields methods l r <=>
    !a. MEM a (sd_labels l) ==> sds_row methods (sd_at l a) (sd_at r a))
Proof
  simp[sdo_fields_def,sds_row_def] >> strip_tac >>
  eq_tac >> strip_tac >- metis_tac[] >>
  metis_tac[sd_missing]
QED

Theorem sds_physical_exact:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  (EVERY (sds_tests methods left lp right rp) grants <=>
   sdo_fields methods (sdc_view left lp grants) (sdc_view right rp grants))
Proof
  strip_tac >>
  `sd_labels (sdc_view left lp grants) = sd_labels (sdc_view right rp grants)`
    by simp[sdc_roster] >>
  simp[sds_fields,sdc_roster,EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  fs[EVERY_MEM] >> metis_tac[sdo_granted_at,sds_grant]
QED

Theorem sds_adaptive_exact:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  (EVERY (sds_tests methods left lp right rp) grants <=>
   !choose fuel. sdd_allowed (sdi_installed methods) choose ==>
      sdd_play fuel (sdi_installed methods)
        (sdi_reply world root tag (sdc_view left lp grants)) choose [] =
      sdd_play fuel (sdi_installed methods)
        (sdi_reply world root tag (sdc_view right rp grants)) choose [])
Proof pure_rewrite_tac[GSYM sdo_transcripts_exact] >> metis_tac[sds_physical_exact]
QED

Theorem sds_separation:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  (sdp_compare (sdi_installed methods) (sdc_view left lp grants)
      (sdc_view right rp grants) = NONE <=> EVERY (sds_tests methods left lp right rp) grants)
Proof simp[sdp_compare_exact,sdo_reads_exact] >> metis_tac[sds_physical_exact]
QED
