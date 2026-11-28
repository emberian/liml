Theory openClockExecution
Ancestors
  capsuleExecution openClockImage capsuleWire capsuleResult vatTranslation
  ml_translator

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
