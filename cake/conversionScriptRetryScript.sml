Theory conversionScriptRetry
Ancestors
  conversionScriptResume conversionScriptWire conversionScriptPacket
  conversionScriptFrame conversionScriptMachine conversionSourceCode
  conversionSource list pair sum option arithmetic

Triviality csw_refused_row:
  csc_step rd act row st = (skip,CSRefused ph op err,final) ==>
  row = CSCAct ph op /\
  ?origin. cs_at ph final.cs_history = SOME origin /\
           act (HD final.cs_history) origin op = INL err
Proof
  Cases_on `row` >> simp[csc_step_def,cs_step_def,LET_THM,AllCaseEqs()] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* After arbitrarily many successful actions and guards, the refusal still
   identifies the very next instruction and the exact archived origin. *)
Theorem csw_refused_instruction:
  !rd act code st ph op err final rest.
    csw_drive rd act code st = (CSRefused ph op err,final,rest) ==>
    ?tail origin. rest = CSCAct ph op :: tail /\
      cs_at ph final.cs_history = SOME origin /\
      act (HD final.cs_history) origin op = INL err
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def] >>
  Cases_on `csc_step rd act row st` >> Cases_on `r` >>
  Cases_on `csw_ok q'` >> simp[] >> rpt strip_tac >> gvs[] >>
  metis_tac[csw_refused_row]
QED

Theorem csw_refused_retry:
  csw_drive rd act code st = (CSRefused ph op err,final,rest) ==>
  csw_drive rd act rest (final with cs_fuel := SUC credit) =
    (CSRefused ph op err,final with cs_fuel := credit,rest)
Proof
  strip_tac >> drule csw_refused_instruction >> strip_tac >> gvs[] >>
  simp[Once csw_drive_def,csc_step_def,cs_step_def,LET_THM,csw_ok_def]
QED

(* Sending back the actual bytes with the same facts and a positive budget
   repeats the refusal at the identical PC, without duplicating an event. *)
Theorem csw_deliver_same_refusal:
  csw_parse input = SOME (fs,pc,code,st) /\ csw_admit pc code st /\
  csw_drive csw_read (csw_act fs) (DROP pc code) st =
      (CSRefused ph op err,final,rest) ==>
  ?packet. csw_resubmit fs (SUC credit) (csw_wire input) = SOME packet /\
    csw_wire packet = csw_reply (CSRefused ph op err)
      (LENGTH code - LENGTH rest) code (final with cs_fuel := credit)
Proof metis_tac[csw_deliver_residual,csw_refused_retry]
QED
