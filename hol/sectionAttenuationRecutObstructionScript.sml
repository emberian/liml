Theory sectionAttenuationRecutObstruction
Ancestors sectionAttenuationSelectorSource sectionAttenuationSelector
          sectionAttenuationWireHandoff sectionAttenuationWire sectionAttenuationReply
          sectionAttenuation sectionDisclosure sectionViewWire scopedOperationProgram
          sectionDisclosureInterface list option pair arithmetic

(* A historical footprint may contain both selector and primitive reads.
   If its answers agree across the two replacements, each divergent run
   makes an authorized, distinguishing read beyond that footprint. *)
Theorem saro_new_separator:
  EVERY (λq. sd_read left q = sd_read right q) footprint /\
  sas_run n methods left catalog choose past <> sas_run n methods right catalog choose past ==>
  (?q. MEM q (sas_queries (sas_run n methods left catalog choose past)) /\
       ~MEM q footprint /\ sdi_installed methods q /\ sd_read left q <> sd_read right q) /\
  (?q. MEM q (sas_queries (sas_run n methods right catalog choose past)) /\
       ~MEM q footprint /\ sdi_installed methods q /\ sd_read left q <> sd_read right q)
Proof
  simp[EVERY_MEM] >> metis_tac[sas_parent_separator]
QED

(* The resident in examples/section_view_regraft.py has inputs route and
   signal in lexical order. The first call appends its reading to the two
   input cells. The second appends the presence bit and the public step. *)
Definition saro_source_def:
  saro_source =
    SOPerform 0 SONat SONat (SOExpr 0 [SOCell 1])
      (SOBranch (SOExpr 0 [SOEq (SOCell 2) (SOLit 4)])
        (SOPerform 1 (SOPair SONat SONat) (SOPair SOBool SONat)
          (SOExpr 0 [SOCell 0; SOLit 7])
          (SOBranch (SOExpr 0 [SOCell 3])
            (SOReturn SONat (SOExpr 0 [SOLit 1]))
            (SOReturn SONat (SOExpr 0 [SOLit 0]))))
        (SOReturn SONat (SOExpr 0 [SOLit 0])))
End

Definition saro_methods_def:
  saro_methods = [0n;1;2;4]
End
Definition saro_catalog_def:
  saro_catalog = [[SATARule 5 40 T NONE []];
                  [SATARule 9 58 T NONE [SATAHop 11 7 300 99]]]
End
Definition saro_old_def:
  saro_old = [(40n,SDRow 3 NONE [])]
End
Definition saro_replacement_def:
  saro_replacement disclose =
    [(40n,SDRow 4 NONE []);
     (58,SDRow 4 NONE (if disclose then [(7,300)] else []))]
End
Definition saro_run_def:
  saro_run rows = sas_run (so_depth saro_source) saro_methods rows saro_catalog
    (sax_choose [2;4] [58;40] saro_source) []
End

Theorem saro_old_run:
  saro_run saro_old =
    ([(SDReading 40,SDNat 3)],SASApplied 0 (SOME [(5,SDRow 3 NONE [])]),
     [SDMember 40; SDReading 40])
Proof EVAL_TAC
QED

Theorem saro_new_runs:
  saro_run (saro_replacement T) =
    ([(SDReading 40,SDNat 4);(SDStep 58 7,SDLocal T 300)],
     SASApplied 1 (SOME [(9,SDRow 4 NONE [(11,99)])]),
     [SDMember 58; SDReading 58; SDStep 58 7]) /\
  saro_run (saro_replacement F) =
    ([(SDReading 40,SDNat 4);(SDStep 58 7,SDLocal F 0)],
     SASApplied 0 (SOME [(5,SDRow 4 NONE [])]),[SDMember 40; SDReading 40])
Proof EVAL_TAC
QED

Theorem saro_selected_packets:
  !b. let rows = saro_replacement b;
          rules = EL (if b then 1 else 0) saro_catalog;
          (journal,result,trace) = saro_run rows in
      saw_decode_reply (saw_service (saw_packet saro_methods rows rules)) =
        SOME (sas_child result,trace)
Proof Cases >> simp[saro_new_runs,sas_child_def] >> EVAL_TAC
QED

(* Recheck both replacement cuts on every actual historical question,
   including the selected primitive's roster test and repeated reading.
   Both replacements fail the first old answer in precisely the same way. *)
Definition saro_old_answers_def:
  saro_old_answers rows = MAP (sd_read rows) (sas_queries (saro_run saro_old))
End
Theorem saro_old_tape_obstruction:
  sas_queries (saro_run saro_old) = [SDReading 40;SDMember 40;SDReading 40] /\
  saro_old_answers saro_old = [SDNat 3;SDBool T;SDNat 3] /\
  (!b. saro_old_answers (saro_replacement b) = [SDNat 4;SDBool T;SDNat 4]) /\
  ~MEM (SDStep 58 7) (sas_queries (saro_run saro_old)) /\
  (!b. MEM (SDStep 58 7) (sas_queries (saro_run (saro_replacement b))))
Proof
  simp[saro_old_answers_def,saro_old_run,sas_queries_def] >>
  rpt conj_tac >> TRY (Cases_on `b`) >> simp[saro_new_runs,sas_queries_def] >> EVAL_TAC
QED

(* The child subscriber can test one granted path index using the native
   view packet. Its result distinguishes the two reissues even when a
   decoder knows every replacement answer at the historical addresses. *)
Definition saro_child_reply_def:
  saro_child_reply rows = OPTION_MAP (λchild. svw_service (svw_packet child (SDStep 9 11)))
    (sas_child (FST (SND (saro_run rows))))
End
Theorem saro_onward_replies:
  saro_child_reply (saro_replacement T) = SOME (svw_answer (SDLocal T 99)) /\
  saro_child_reply (saro_replacement F) = SOME (svw_answer (SDLocal F 0)) /\
  svw_answer (SDLocal T 99) <> svw_answer (SDLocal F 0)
Proof simp[saro_child_reply_def,saro_new_runs,sas_child_def] >> EVAL_TAC
QED

Theorem saro_no_old_tape_decoder:
  ~?decode. !b. decode (saro_old_answers (saro_replacement b)) =
                 saro_child_reply (saro_replacement b)
Proof
  strip_tac >>
  first_x_assum (fn th => map_every (fn b => mp_tac (Q.SPEC b th)) [`T`,`F`]) >>
  simp[saro_old_tape_obstruction,saro_onward_replies]
QED
