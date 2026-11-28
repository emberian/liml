Theory sectionAttenuationSelectorWire
Ancestors sectionAttenuationSelector sectionAttenuationSelectorSource scopedOperationProgram
          sectionAttenuationWireHandoff sectionAttenuationWire
          sectionAttenuationReply sectionAttenuation sectionDisclosure sectionViewWire
          list option pair arithmetic

(* On a successful source return, both the admitted child and a later static
   refusal are the output of the same decoded mode-3 request. *)
Theorem sasw_execution:
  sas_select n methods rows choose past = (journal,SASIndex i) /\
  oEL i catalog = SOME rules /\ saw_methods methods /\ svw_wf rows ==>
  ?child trace.
    sas_run n methods rows catalog choose past = (journal,SASApplied i child,trace) /\
    saw_decode_reply (saw_service (saw_packet methods rows rules)) = SOME (child,trace) /\
    (!table. child = SOME table ==> !q.
       svw_service (svw_packet table q) = svw_answer (sd_read table q))
Proof simp[sas_run_def,sas_stage_def] >> metis_tac[sawh_decode,sawh_read_child]
QED

Triviality sasw_ordinal:
  sas_run n methods rows catalog choose past = (journal,SASApplied i child,trace) ==>
  sas_select n methods rows choose past = (journal,SASIndex i)
Proof
  Cases_on `sas_select n methods rows choose past` >> Cases_on `r` >>
  simp[sas_run_def,sas_stage_def] >>
  Cases_on `oEL n' catalog` >> simp[] >> metis_tac[]
QED

Theorem sasw_authored_execution:
  sas_select budget methods rows (sax_choose aliases cells p) [] = (journal,SASIndex i) /\
  oEL i catalog = SOME rules /\ saw_methods methods /\ svw_wf rows ==>
  so_run cells [] (MAP sax_reply journal) p = SOValue SONat i /\
  ?child trace.
    sas_run budget methods rows catalog (sax_choose aliases cells p) [] =
      (journal,SASApplied i child,trace) /\
    saw_decode_reply (saw_service (saw_packet methods rows rules)) = SOME (child,trace) /\
    (!table. child = SOME table ==> !q.
       svw_service (svw_packet table q) = svw_answer (sd_read table q))
Proof metis_tac[sasw_execution,sax_selected_source]
QED

(* Two parent tables can have unrelated private/unqueried cells. Only the
   computation from the first parent is needed to know which reads to compare. *)
Theorem sasw_recheck:
  sas_select n methods left choose past = (journal,SASIndex i) /\
  oEL i catalog = SOME rules /\ saw_methods methods /\ svw_wf left /\ svw_wf right /\
  EVERY (λq. sd_read left q = sd_read right q)
        (sas_queries (sas_run n methods left catalog choose past)) ==>
  sas_select n methods right choose past = (journal,SASIndex i) /\
  saw_service (saw_packet methods right rules) = saw_service (saw_packet methods left rules)
Proof
  strip_tac >>
  `sas_run n methods right catalog choose past = sas_run n methods left catalog choose past`
     by metis_tac[sas_run_replay] >>
  `sas_run n methods left catalog choose past =
      (journal,SASApplied i (sat_apply methods left rules),sat_trace methods left rules)`
    by simp[sas_run_def,sas_stage_def] >>
  conj_tac >- metis_tac[sasw_ordinal] >>
  qpat_x_assum `EVERY _ _` mp_tac >> simp[sas_queries_def,EVERY_APPEND] >>
  metis_tac[saw_recheck]
QED

(* Each static grant stage has the same observation at either cut. A reached
   selector read still controls whether there is a marker in the child. *)
Definition sasw_marker_def:
  sasw_marker = [SATARule 7 42 F NONE []]
End
Definition sasw_choose_def:
  sasw_choose [] = SASAsk (SDReading 42) /\
  sasw_choose ((q,v)::past) = SASPick (if v = SDNat 1 then 1 else 0)
End
Definition sasw_parent_def:
  sasw_parent value = [(42,SDRow value NONE [])]
End

Theorem sasw_choice_discloses:
  let catalog = [ []; sasw_marker ]; methods = [1;2];
      first = sasw_parent 0; second = sasw_parent 1
  in EVERY (λrules. sat_apply methods first rules = sat_apply methods second rules /\
                     sat_trace methods first rules = sat_trace methods second rules) catalog /\
     sas_run 1 methods first catalog sasw_choose [] =
       ([(SDReading 42,SDNat 0)],SASApplied 0 (SOME []),[]) /\
     sas_run 1 methods second catalog sasw_choose [] =
       ([(SDReading 42,SDNat 1)],SASApplied 1 (SOME [(7,SDRow 0 NONE [])]),[SDMember 42]) /\
     sd_read [] (SDMember 7) = SDBool F /\
     sd_read [(7,SDRow 0 NONE [])] (SDMember 7) = SDBool T
Proof EVAL_TAC
QED

Theorem sasw_budget_and_refusal:
  sas_run 0 [1;2] (sasw_parent 1) [ []; sasw_marker ] sasw_choose [] =
    ([],SASPending (SDReading 42),[]) /\
  sas_run 1 [1] (sasw_parent 1) [ []; sasw_marker ] sasw_choose [] =
    ([],SASRefused,[]) /\
  sas_run 0 [1] (sasw_parent 1) [ [] ] (K (SASPick 1)) [] = ([],SASUnknown 1,[])
Proof EVAL_TAC
QED
