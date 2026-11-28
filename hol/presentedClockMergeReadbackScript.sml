Theory presentedClockMergeReadback
Ancestors presentedClockMergeSummary presentedClockMergeSupport presentedClockMergeFibers
          presentedClockMergeReport presentedClockMerge list pair option arithmetic

Definition pcmv_selected_def:
  pcmv_selected mode labels bits c <=>
    pcmv_selection mode (pcmv_visible bits (pcmv_points labels c))
      (pcmv_hidden bits (pcmv_points labels c)) = SOME T
End

(* Comparing two valid archives at the very same frustum recovers precisely
   the ordered subsequence paid to each selected class. Payments at hidden
   classes and interleavings between classes do not affect these bytes. *)
Theorem pcmv_same_record:
  pcmv_record mode labels bits rows c = pcmv_record mode labels bits other c <=>
  (pcmv_selected mode labels bits c ==>
    pcmv_local labels c rows = pcmv_local labels c other)
Proof rw[pcmv_selected_def,pcmv_record_def,LET_THM] >> metis_tac[]
QED

Theorem pcmv_same_records:
  pcmv_records mode labels bits rows = pcmv_records mode labels bits other <=>
  !c. MEM c (pcmv_groups labels) /\ pcmv_selected mode labels bits c ==>
      pcmv_local labels c rows = pcmv_local labels c other
Proof simp[pcmv_records_def,MAP_CONG,MAP_EQ_f,pcmv_same_record] >> metis_tac[]
QED

Theorem pcmv_frustum_readback:
  pcmv_valid mode ndict labels bits rows /\ pcmv_valid mode ndict' labels bits other /\
  (mode <> 2 \/ pcmv_mixed bits labels = NONE) ==>
  (pcmv_service mode ndict labels bits rows = pcmv_service mode ndict' labels bits other <=>
   !c. MEM c (pcmv_groups labels) /\ pcmv_selected mode labels bits c ==>
       pcmv_local labels c rows = pcmv_local labels c other)
Proof rw[pcmv_service_def,LET_THM,pcmv_same_records]
QED
