Theory sectionDisclosureNativeSecurity
Ancestors sectionViewService sectionViewWire sectionDisclosureSecurity
  sectionDisclosureOrder sectionDisclosureObservations sectionDisclosureGrant
  sectionDisclosureProbe sectionDisclosureBit sectionDisclosureInterface sectionDisclosure
  wordWorkerResult ml_translator list pair option arithmetic

Triviality svs_bit_bound:
  sdc_bit reading evidence < 5
Proof
  Cases_on `evidence` >> Cases_on `reading` >>
  simp[sdc_bit_def,sdb_reading_def,sdb_signs_exact] >> rw[]
QED

Theorem svs_projection_wf:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  svw_wf (sdc_view classes routes grants)
Proof
  strip_tac >>
  `ALL_DISTINCT (sd_labels (sdc_view classes routes grants)) /\
    sdo_route_keys (sdc_view classes routes grants)` by metis_tac[sdo_view_unique] >>
  fs[svw_wf_def,sd_labels_def,sdo_route_keys_def,EVERY_MEM] >>
  simp[sdc_view_def,MEM_MAP,PULL_EXISTS] >>
  Cases >> simp[sdc_emit_def,sd_value_def,svs_bit_bound] >>
  metis_tac[sdc_view_def,MEM_MAP,sdc_emit_def]
QED

(* The checks on private evidence, presence of tokens, and authorized route
   offsets are both necessary and sufficient for every installed call on
   the translated service to return the same sequence of natural words. *)
Theorem svs_physical_native_exact:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  (EVERY (sds_tests methods left lp right rp) grants <=>
   !q. sdi_installed methods q ==>
     ?out. AppReturns (LIST_TYPE NUM (svw_packet (sdc_view left lp grants) q))
             svq_service_v (LIST_TYPE NUM out) /\
           AppReturns (LIST_TYPE NUM (svw_packet (sdc_view right rp grants) q))
             svq_service_v (LIST_TYPE NUM out))
Proof strip_tac >> simp[svq_native_observations,svs_projection_wf,sds_physical_exact]
QED

(* A failed physical comparison produces one installed query; the native
   service returns different encoded values on that same query. *)
Theorem svs_native_separator:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants /\
  ~EVERY (sds_tests methods left lp right rp) grants ==>
  ?q xs ys.
    sdp_compare (sdi_installed methods) (sdc_view left lp grants)
      (sdc_view right rp grants) = SOME q /\ sdi_installed methods q /\ xs <> ys /\
    AppReturns (LIST_TYPE NUM (svw_packet (sdc_view left lp grants) q))
        svq_service_v (LIST_TYPE NUM xs) /\
    AppReturns (LIST_TYPE NUM (svw_packet (sdc_view right rp grants) q))
        svq_service_v (LIST_TYPE NUM ys)
Proof
  strip_tac >>
  Cases_on `sdp_compare (sdi_installed methods) (sdc_view left lp grants)
               (sdc_view right rp grants)`
  >- metis_tac[sds_separation] >>
  drule sdp_witness >> strip_tac >>
  qexistsl_tac [`x`,`svw_answer (sd_read (sdc_view left lp grants) x)`,
                    `svw_answer (sd_read (sdc_view right rp grants) x)`] >>
  simp[svq_native_query,svs_projection_wf,svw_answer_faithful]
QED
