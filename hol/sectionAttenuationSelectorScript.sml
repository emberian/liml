Theory sectionAttenuationSelector
Ancestors sectionAttenuationAuthority sectionAttenuation sectionDisclosure
          sectionDisclosureInterface list option pair arithmetic

Datatype:
  sas_action = SASRefuse | SASPick num | SASAsk sd_query
End
Datatype:
  sas_status = SASDenied | SASNeed sd_query | SASIndex num
End

(* Fuel counts only newly answered calls. A terminal return, source fault,
   or attempt to call an unheld method takes no fuel and exposes no answer. *)
Definition sas_zero_def:
  sas_zero methods SASRefuse = SASDenied /\
  sas_zero methods (SASPick i) = SASIndex i /\
  sas_zero methods (SASAsk q) =
    (if sdi_installed methods q then SASNeed q else SASDenied)
End
Definition sas_select_def:
  sas_select 0 methods rows choose past = ([],sas_zero methods (choose past)) /\
  sas_select (SUC n) methods rows choose past =
    case choose past of SASRefuse => ([],SASDenied) | SASPick i => ([],SASIndex i)
    | SASAsk q =>
        if sdi_installed methods q then
          let event = (q,sd_read rows q);
              (suffix,st) = sas_select n methods rows choose (past ++ [event])
          in (event::suffix,st)
        else ([],SASDenied)
End

Theorem sas_budget:
  !n past. LENGTH (FST (sas_select n methods rows choose past)) <= n
Proof
  Induct >> simp[sas_select_def] >> gen_tac >> Cases_on `choose past` >> simp[] >>
  rw[] >> Cases_on `sas_select n methods rows choose (past ++ [(s,sd_read rows s)])` >>
  first_x_assum (qspec_then `past ++ [(s,sd_read rows s)]` mp_tac) >> simp[]
QED

Theorem sas_reads:
  !n past. EVERY (λ(q,v). sdi_installed methods q /\ v = sd_read rows q)
                 (FST (sas_select n methods rows choose past))
Proof
  Induct >> simp[sas_select_def] >> gen_tac >> Cases_on `choose past` >>
  simp[] >> rw[] >> Cases_on `sas_select n methods rows choose (past ++ [(s,sd_read rows s)])` >>
  first_x_assum (qspec_then `past ++ [(s,sd_read rows s)]` mp_tac) >> simp[]
QED

Theorem sas_selector_replay:
  !n past.
  EVERY (λ(q,v). sd_read right q = v) (FST (sas_select n methods left choose past)) ==>
    sas_select n methods right choose past = sas_select n methods left choose past
Proof
  Induct >> simp[sas_select_def] >> gen_tac >> Cases_on `choose past` >>
  simp[] >> rw[] >>
  Cases_on `sas_select n methods left choose (past ++ [(s,sd_read left s)])` >>
  fs[] >> metis_tac[]
QED

Theorem sas_selector_exact:
  sas_select n methods right choose past = sas_select n methods left choose past <=>
  EVERY (λ(q,v). sd_read right q = v) (FST (sas_select n methods left choose past))
Proof
  reverse eq_tac >- metis_tac[sas_selector_replay] >> strip_tac >>
  pop_assum (assume_tac o SYM) >> asm_rewrite_tac[] >>
  mp_tac (Q.SPECL [`n`,`past`] (Q.INST [`rows` |-> `right`] sas_reads)) >>
  simp[EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Datatype:
  sas_result = SASRefused | SASPending sd_query | SASUnknown num |
               SASApplied num (((num # sd_row) list) option)
End
Definition sas_stage_def:
  sas_stage methods rows catalog SASDenied = (SASRefused,[]) /\
  sas_stage methods rows catalog (SASNeed q) = (SASPending q,[]) /\
  sas_stage methods rows catalog (SASIndex i) =
    case oEL i catalog of NONE => (SASUnknown i,[]) | SOME rules =>
      (SASApplied i (sat_apply methods rows rules),sat_trace methods rows rules)
End
Definition sas_run_def:
  sas_run n methods rows catalog choose past =
    let (journal,st) = sas_select n methods rows choose past in
    (journal,sas_stage methods rows catalog st)
End
Definition sas_queries_def:
  sas_queries (journal,result,acquired) = MAP FST journal ++ acquired
End
Definition sas_child_def:
  sas_child (SASApplied i child) = child /\ sas_child SASRefused = NONE /\
  sas_child (SASUnknown i) = NONE /\ sas_child (SASPending q) = NONE
End

Triviality sas_stage_replay:
  EVERY (λq. sd_read left q = sd_read right q) (SND (sas_stage methods left catalog st)) ==>
  sas_stage methods right catalog st = sas_stage methods left catalog st
Proof Cases_on `st` >> simp[sas_stage_def] >>
  Cases_on `oEL n catalog` >> simp[] >> metis_tac[sat_replay]
QED

Theorem sas_run_replay:
  EVERY (λq. sd_read left q = sd_read right q)
        (sas_queries (sas_run n methods left catalog choose past)) ==>
  sas_run n methods right catalog choose past = sas_run n methods left catalog choose past
Proof
  Cases_on `sas_select n methods left choose past` >> rename1 `_ = (journal,st)` >>
  Cases_on `sas_stage methods left catalog st` >> rename1 `_ = (result,acquired)` >>
  simp[sas_run_def,sas_queries_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD] >>
  strip_tac >>
  `EVERY (λ(q,v). sd_read right q = v) journal` by
    (mp_tac (Q.SPECL [`n`,`past`] (Q.INST [`rows` |-> `left`] sas_reads)) >>
     simp[EVERY_MEM,FORALL_PROD] >> metis_tac[FST]) >>
  `sas_select n methods right choose past = (journal,st)` by metis_tac[sas_selector_replay,FST] >>
  `EVERY (λq. sd_read left q = sd_read right q) acquired` by (simp[EVERY_MEM] >> metis_tac[]) >>
  `sas_stage methods right catalog st = (result,acquired)` by metis_tac[sas_stage_replay,SND] >>
  simp[]
QED

Theorem sas_run_installed:
  EVERY (sdi_installed methods) (sas_queries (sas_run n methods rows catalog choose past))
Proof
  Cases_on `sas_select n methods rows choose past` >> rename1 `_ = (journal,st)` >>
  `EVERY (sdi_installed methods) (MAP FST journal)` by
    (mp_tac (Q.SPECL [`n`,`past`] sas_reads) >>
     simp[EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD] >> metis_tac[FST,PAIR]) >>
  Cases_on `st` >> simp[sas_queries_def,sas_run_def,sas_stage_def] >>
  Cases_on `oEL n' catalog` >> simp[sas_queries_def,sat_trace_installed]
QED

Theorem sas_public_noninterference:
  saa_agree methods left right ==>
  sas_run n methods right catalog choose past = sas_run n methods left catalog choose past
Proof
  strip_tac >> irule sas_run_replay >> fs[saa_agree_def,EVERY_MEM] >>
  metis_tac[sas_run_installed,EVERY_MEM]
QED

Theorem sas_child_dialogue:
  EVERY (λq. sd_read left q = sd_read right q)
        (sas_queries (sas_run n methods left catalog choose past)) ==>
  saa_observe world root tag held subscriber fuel
    (sas_child (FST (SND (sas_run n methods right catalog choose past)))) =
  saa_observe world root tag held subscriber fuel
    (sas_child (FST (SND (sas_run n methods left catalog choose past))))
Proof metis_tac[sas_run_replay]
QED

Theorem sas_parent_separator:
  sas_run n methods right catalog choose past <> sas_run n methods left catalog choose past ==>
  ?q. MEM q (sas_queries (sas_run n methods left catalog choose past)) /\
      sdi_installed methods q /\ sd_read left q <> sd_read right q
Proof
  strip_tac >> CCONTR_TAC >>
  `EVERY (λq. sd_read left q = sd_read right q)
       (sas_queries (sas_run n methods left catalog choose past))` by
    (simp[EVERY_MEM] >> metis_tac[sas_run_installed,EVERY_MEM]) >>
  metis_tac[sas_run_replay]
QED
