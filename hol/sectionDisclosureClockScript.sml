Theory sectionDisclosureClock
Ancestors sectionDisclosureGrant sectionDisclosureBit presentedClockMergeReadback
  presentedClockMergeSummary presentedClockMergeReport presentedClockMergeSupport
  presentedClockMergeFibers presentedClockMerge presentedClockPartition
  list rich_list pair option arithmetic combin

(* Map the numeric dictionary index only after selecting the paid class.
   The original full tokens stay on the issuing side of the disclosure. *)
Definition sdl_receipts_def:
  sdl_receipts dict (paid:pcmv_row list) =
    MAP (λr. (pcm_value r = 1,dict (pcm_origin r))) paid
End

Definition sdl_support_def:
  sdl_support mode labels bits rows dict point =
    let c = pcp_label labels point in
    if point < LENGTH labels /\ pcmv_selected mode labels bits c then
      SOME (sdl_receipts dict (pcmv_local labels c rows))
    else NONE
End

Triviality sdl_receipt_reading:
  pcmv_bits paid ==> sdb_reading (MAP FST (sdl_receipts dict paid)) = SUC (pcmv_tag paid)
Proof simp[sdl_receipts_def,MAP_MAP_o,o_DEF,sdb_clock_reading]
QED

Triviality sdl_receipt_member:
  MEM tok (MAP SND (sdl_receipts dict paid)) <=>
    ?r. MEM r paid /\ dict (pcm_origin r) = tok
Proof rewrite_tac[sdl_receipts_def,MAP_MAP_o] >> simp[o_DEF,MEM_MAP] >> metis_tac[]
QED

Triviality sdl_valid_bits:
  pcmv_valid mode ndict labels bits rows ==>
    pcmv_bits (pcmv_local labels c rows)
Proof
  simp[pcmv_valid_def,pcmv_bits_def,EVERY_MEM,FORALL_PROD,pcmv_local_mem,pcm_value_def] >>
  metis_tac[DECIDE ``n <= 1 ==> n = 0 \/ n = 1``]
QED

Theorem sdl_class_record:
  point < LENGTH labels /\ c = EL point labels /\
  pcmv_record mode labels bits rows c = (c,seen,size,on,tag,paid) ==>
  sdl_support mode labels bits rows dict point =
    (if on = 1 then SOME (sdl_receipts dict paid) else NONE)
Proof
  Cases_on `pcmv_selected mode labels bits c` >>
  fs[pcmv_selected_def,pcmv_record_def,sdl_support_def,pcp_label_def] >> rw[] >> gvs[]
QED

(* A successful worker report contains a class row for each valid point.
   Its fifth word is the existing status tag and its last field is exactly
   the paid triples actually emitted, including their dictionary indices. *)
Theorem sdl_report_has_class:
  pcmv_service mode ndict labels bits rows = pcmv_report records /\ point < LENGTH labels ==>
    ?seen size on tag paid. MEM (EL point labels,seen,size,on,tag,paid) records
Proof
  simp[pcmv_service_report] >> strip_tac >>
  `pcp_canonical labels` by metis_tac[pcmv_valid_def,pcmv_labels_canonical] >>
  `MEM (EL point labels) (pcmv_groups labels)` by
    (imp_res_tac pcmv_cover >> fs[pcp_label_def]) >>
  gvs[pcmv_records_class,pcmv_record_def] >> metis_tac[]
QED

Theorem sdl_emitted:
  pcmv_service mode (LENGTH tokens) labels bits rows = pcmv_report records /\
  point < LENGTH labels /\ MEM (EL point labels,seen,size,on,tag,paid) records ==>
  (sdc_bit reading (sdl_support mode labels bits rows (λi. EL i tokens) point) =
     if on = 1 /\ reading then SUC tag else 0) /\
  (sdc_holds (sdl_support mode labels bits rows (λi. EL i tokens) point) tok <=>
     on = 1 /\ ?r. MEM r paid /\ EL (pcm_origin r) tokens = tok) /\
  (!r. MEM r paid ==> pcm_origin r < LENGTH tokens)
Proof
  simp[pcmv_service_report] >> strip_tac >> gvs[pcmv_records_class] >>
  `c = EL point labels` by
    (qpat_x_assum `_ = pcmv_record _ _ _ _ _` mp_tac >> simp[pcmv_record_def]) >>
  gvs[] >>
  `sdl_support mode labels bits rows (λi. EL i tokens) point =
   (if on = 1 then SOME (sdl_receipts (λi. EL i tokens) paid) else NONE)`
    by metis_tac[sdl_class_record] >>
  Cases_on `pcmv_selected mode labels bits (EL point labels)` >>
  fs[pcmv_selected_def,pcmv_record_def] >>
  gvs[sdc_bit_def,sdc_holds_def,sdl_receipt_member,sdl_receipt_reading,sdl_valid_bits] >>
  `pcmv_bits (pcmv_local labels (EL point labels) rows)` by metis_tac[sdl_valid_bits] >>
  simp[sdl_receipt_reading,pcmv_local_mem,FORALL_PROD,pcm_origin_def] >>
  fs[pcmv_valid_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED
