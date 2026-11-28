Theory openClockExecution
Ancestors
  capsuleExecution openClockImage capsuleWire capsuleResult vatTranslation
  openClockOrigin openClockSeparation capsuleObservation ml_translator

(* The worker accepts materialized view facts on its existing portable image
   entry point. The source front end records physical receipts separately. *)
Definition oc_packet_def:
  oc_packet vs old new entry tape raw grants fuel =
    27::oi_packet old new entry tape (oc_facts vs tape new raw) grants fuel
End

Theorem oc_translated_exact:
  AppReturns (LIST_TYPE NUM (oc_packet vs old new entry tape raw grants fuel))
    vat_wire_v (LIST_TYPE NUM words) <=>
  oi_result (oc_image_run vs old new entry tape raw grants fuel) = words
Proof simp[oc_packet_def,translated_capsule_exact,oc_image_run_def]
QED

Theorem oc_translated_fusion:
  AppReturns (LIST_TYPE NUM (oc_packet (vs ++ ws) old new entry tape raw grants fuel))
    vat_wire_v (LIST_TYPE NUM words) <=>
  AppReturns (LIST_TYPE NUM
    (oc_packet vs old new entry tape (oc_middle vs ws tape new raw) grants fuel))
    vat_wire_v (LIST_TYPE NUM words)
Proof simp[oc_translated_exact,oc_image_fusion]
QED

Theorem oc_worker_observe:
  AppReturns (LIST_TYPE NUM (oc_packet vs old new entry tape raw grants fuel))
    vat_wire_v (LIST_TYPE NUM words) ==>
  oi_observe words = SOME (oc_image_run vs old new entry tape raw grants fuel)
Proof
  simp[oc_translated_exact,oc_image_run_def] >>
  metis_tac[oi_observe_packet,oi_wire_packet]
QED

Theorem oc_worker_origins:
  AppReturns (LIST_TYPE NUM (oc_packet vs old new entry tape raw grants fuel))
    vat_wire_v (LIST_TYPE NUM words) /\ oi_observe words = SOME (out,kept) ==>
  ?!physical. LIST_REL (oco_receipt vs (ALOOKUP raw)) kept physical
Proof metis_tac[oc_worker_observe,oco_image_origins,optionTheory.SOME_11]
QED

Triviality result_outcome:
  !r s. oi_result r = oi_result s ==> FST r = FST s
Proof Cases >> Cases >> simp[oi_result_injective]
QED

Theorem oc_worker_cut_equivalence:
  (!old new entry tape grants fuel words.
     oi_image_ok old entry /\ oi_image_ok new entry ==>
     (AppReturns (LIST_TYPE NUM (oc_packet vs old new entry tape raw grants fuel))
        vat_wire_v (LIST_TYPE NUM words) <=>
      AppReturns (LIST_TYPE NUM (oc_packet ws old new entry tape other grants fuel))
        vat_wire_v (LIST_TYPE NUM words))) <=>
  oc_cut vs (ALOOKUP raw) = oc_cut ws (ALOOKUP other)
Proof
  pure_rewrite_tac[oc_translated_exact] >> eq_tac
  >- (strip_tac >> irule (fst (EQ_IMP_RULE ocs_contextual_equivalence)) >>
      rpt strip_tac >> irule result_outcome >> metis_tac[])
  >> strip_tac >> rpt gen_tac >> strip_tac >>
  `oc_image_run vs old new entry tape raw grants fuel =
    oc_image_run ws old new entry tape other grants fuel`
     by (irule ocs_resident_locality >> simp[]) >> simp[]
QED
