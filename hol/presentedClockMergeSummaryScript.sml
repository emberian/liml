Theory presentedClockMergeSummary
Ancestors
  presentedClockMergeFibers presentedClockMergeSupport presentedClockMergeReport
  presentedClockComponents presentedClockPartition list pair option arithmetic

(* The dictionary size binds only a reference range. The caller supplies
   the paid rows and the proof/route dictionary to which those rows refer. *)
Definition pcmv_labels_ok_def:
  pcmv_labels_ok labels = EVERY (λx.
    let c = pcp_label labels x in
    c <= x /\ pcp_label labels c = c) (GENLIST I (LENGTH labels))
End

Definition pcmv_valid_def:
  pcmv_valid mode ndict labels bits (rows:(num # num # num) list) =
    (mode <= 2 /\ pcmv_labels_ok labels /\ LENGTH bits = LENGTH labels /\
     EVERY (λb. b <= 1) bits /\ ALL_DISTINCT rows /\
     EVERY (λ(x,b,i). x < LENGTH labels /\ b <= 1 /\ i < ndict) rows)
End

Theorem pcmv_labels_canonical:
  pcmv_labels_ok labels <=> pcp_canonical labels
Proof
  simp[pcmv_labels_ok_def,pcp_canonical_def,EVERY_MEM,MEM_GENLIST,LET_THM] >>
  eq_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `x` mp_tac) >> simp[pcp_label_def] >>
  Cases_on `EL x labels <= x` >> simp[] >>
  `EL x labels < LENGTH labels` by decide_tac >> simp[]
QED

Definition pcmv_record_def:
  pcmv_record mode labels bits rows c =
    let members = pcmv_points labels c;
        visible = pcmv_visible bits members;
        on = (pcmv_selection mode visible (pcmv_hidden bits members) = SOME T);
        localRows = if on then pcmv_local labels c rows else []
    in (c,LENGTH visible,LENGTH members,if on then 1n else 0,
        pcmv_tag localRows,localRows)
End

Definition pcmv_records_def:
  pcmv_records mode labels bits rows =
    MAP (pcmv_record mode labels bits rows) (pcmv_groups labels)
End

Definition pcmv_service_def:
  pcmv_service mode ndict labels bits rows =
    if ~pcmv_valid mode ndict labels bits rows then [0n] else
    let mixed = if mode = 2 then pcmv_mixed bits labels else NONE in
    case mixed of SOME (c,yes,no) => [2;c;yes;no]
    | NONE => pcmv_report (pcmv_records mode labels bits rows)
End

Theorem pcmv_service_nonempty:
  pcmv_service mode ndict labels bits rows <> []
Proof
  rw[pcmv_service_def,LET_THM] >> rpt CASE_TAC >> simp[pcmv_report_def]
QED

Theorem pcmv_records_class:
  MEM record (pcmv_records mode labels bits rows) <=>
  ?c. MEM c (pcmv_groups labels) /\ record = pcmv_record mode labels bits rows c
Proof simp[pcmv_records_def,MEM_MAP] >> metis_tac[]
QED

Theorem pcmv_selected_record:
  pcmv_selection mode (pcmv_visible bits (pcmv_points labels c))
    (pcmv_hidden bits (pcmv_points labels c)) = SOME T ==>
  pcmv_record mode labels bits rows c =
    (c,LENGTH (pcmv_visible bits (pcmv_points labels c)),LENGTH (pcmv_points labels c),
     1,pcmv_tag (pcmv_local labels c rows),pcmv_local labels c rows)
Proof simp[pcmv_record_def,LET_THM]
QED

Theorem pcmv_hidden_record:
  pcmv_selection mode (pcmv_visible bits (pcmv_points labels c))
    (pcmv_hidden bits (pcmv_points labels c)) <> SOME T ==>
  pcmv_record mode labels bits rows c =
    (c,LENGTH (pcmv_visible bits (pcmv_points labels c)),LENGTH (pcmv_points labels c),
     0,0,[])
Proof simp[pcmv_record_def,LET_THM,pcmv_tag_def]
QED

Theorem pcmv_strict_failure:
  pcmv_service mode ndict labels bits rows = [2;c;yes;no] <=>
  pcmv_valid mode ndict labels bits rows /\ mode = 2 /\
  pcmv_mixed bits labels = SOME (c,yes,no)
Proof
  Cases_on `pcmv_valid mode ndict labels bits rows` >>
  Cases_on `mode = 2` >> Cases_on `pcmv_mixed bits labels` >>
  gvs[pcmv_service_def,LET_THM,pcmv_report_def] >> PairCases_on `x` >> simp[]
QED

Theorem pcmv_service_report:
  pcmv_service mode ndict labels bits rows = pcmv_report records <=>
  pcmv_valid mode ndict labels bits rows /\
  (mode <> 2 \/ pcmv_mixed bits labels = NONE) /\
  records = pcmv_records mode labels bits rows
Proof
  `[0] <> pcmv_report records /\ !c yes no. [2;c;yes;no] <> pcmv_report records`
    by simp[pcmv_report_def] >>
  Cases_on `pcmv_valid mode ndict labels bits rows` >> simp[pcmv_service_def,LET_THM] >>
  Cases_on `mode = 2` >> simp[] >>
  TRY (Cases_on `pcmv_mixed bits labels` >> simp[] >> TRY (PairCases_on `x` >> simp[])) >>
  metis_tac[]
QED
