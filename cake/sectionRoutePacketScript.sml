Theory sectionRoutePacket
Ancestors sectionRouteLookup presentedClockMergeExecution presentedClockMergeWire
          presentedClockMergeReport presentedClockMergeSupport presentedClockMergeSummary
          presentedClockMergeFibers presentedClockMergeReadback presentedClockMerge
          presentedClockPartition ml_translator list pair option arithmetic

Definition srp_class_def:
  srp_class ((c,v,n,on,tag,rows):pcmv_record) = c
End
Definition srp_lookup_def:
  srp_lookup c words =
    OPTION_BIND (pcmv_read_report words) (FIND (λrecord. srp_class record = c))
End

Triviality srp_class_record[simp]:
  srp_class (pcmv_record mode reps bs rows c) = c
Proof simp[pcmv_record_def,LET_THM,srp_class_def]
QED

Triviality srp_find_class:
  !cs. FIND (λrecord. srp_class record = c) (MAP (pcmv_record mode reps bs rows) cs) =
    if MEM c cs then SOME (pcmv_record mode reps bs rows c) else NONE
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

(* Same word result as the released CakeML function. Invalid packets and
   strict splits cannot supply a per-class row. No provenance bytes travel
   in this response: only row indices into the host's original dictionary. *)
Theorem srp_native_lookup:
  AppReturns (LIST_TYPE NUM (pcm_packet mode (LENGTH dict) reps bs rows))
             pcm_wire_v (LIST_TYPE NUM out) ==>
  (srp_lookup c out =
   if pcmv_valid mode (LENGTH dict) reps bs rows /\
      (mode <> 2 \/ pcmv_mixed bs reps = NONE) /\ MEM c (pcmv_groups reps)
   then SOME (pcmv_record mode reps bs rows c) else NONE)
Proof
  strip_tac >> simp[srp_lookup_def] >> Cases_on ‘pcmv_read_report out’ >>
  imp_res_tac pcm_native_report_readback >> gvs[pcmv_records_def,srp_find_class] >>
  metis_tac[NOT_SOME_NONE]
QED

Theorem srp_native_seek:
  AppReturns (LIST_TYPE NUM (pcm_packet mode (LENGTH dict) reps bs rows))
             pcm_wire_v (LIST_TYPE NUM out) ==>
  ((?record ordinal. srp_lookup c out = SOME record /\
                     srl_seek dict t record = SOME (SOME ordinal)) <=>
   pcmv_valid mode (LENGTH dict) reps bs rows /\
   (mode <> 2 \/ pcmv_mixed bs reps = NONE) /\ MEM c (pcmv_groups reps) /\
   pcmv_selected mode reps bs c /\
   ?x b. MEM (x,b,t) (srl_decode dict rows) /\ pcp_label reps x = c)
Proof
  strip_tac >> drule srp_native_lookup >> disch_then (qspec_then ‘c’ assume_tac) >>
  simp[SF CONJ_ss] >> rw[] >> metis_tac[srl_seek_survival]
QED

Theorem srp_native_reroute:
  AppReturns (LIST_TYPE NUM (pcm_packet mode (LENGTH dict) reps bs rows))
             pcm_wire_v (LIST_TYPE NUM out) /\ srp_lookup c out = SOME record ==>
  let ts = srl_addresses dict (pcmv_local reps c rows) in
  (srl_reroute dict basis seed rankn record = SOME (SOME (i,t)) <=>
   pcmv_selected mode reps bs c /\ i < LENGTH ts /\ EL i ts = t /\ basis t = seed /\
   rankn = LENGTH (FILTER (λu. basis u = seed) (TAKE i ts)))
Proof
  strip_tac >> drule srp_native_lookup >> disch_then (qspec_then ‘c’ mp_tac) >>
  simp[] >> rw[] >> metis_tac[REWRITE_RULE [LET_THM] srl_reroute_ordinal]
QED

(* The native range check discharges the dictionary lookup side condition.
   This is the exact boundary where the host replaces an index with the
   full address of its proof document, preserving order and repetitions. *)
Theorem srp_native_dictionary:
  AppReturns (LIST_TYPE NUM (pcm_packet mode (LENGTH docs) reps bs rows))
             pcm_wire_v (LIST_TYPE NUM out) /\ srp_lookup c out = SOME recd ==>
  srl_open (MAP encode docs) recd = OPTION_MAP (MAP encode) (srl_open docs recd)
Proof
  strip_tac >> drule srp_native_lookup >> disch_then (qspec_then ‘c’ mp_tac) >>
  simp[] >> rw[] >> gvs[] >>
  ‘EVERY (λ(x,b,i). i < LENGTH docs) (pcmv_local reps c rows)’ by
    (fs[pcmv_valid_def,EVERY_MEM,FORALL_PROD,pcmv_local_mem] >> metis_tac[]) >>
  Cases_on ‘pcmv_selected mode reps bs c’ >> simp[srl_open_record,srl_dictionary_map]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRoutePacket");
