Theory sectionAttenuation
Ancestors sectionAttenuationRoster sectionViewWire sectionDisclosure sectionDisclosureGrant
  sectionDisclosureInterface list rich_list alist option pair arithmetic

(* A receiver gives each selected parent alias a child name. An optional
   handle or step grant names both the public parent value it expects and
   the public child value it will emit on that match. *)
Datatype:
  sat_hop = SATAHop num num num num
End
Datatype:
  sat_rule = SATARule num num bool ((num # num) option) (sat_hop list)
End
Definition sat_index_def: sat_index (SATAHop i j old new) = i
End
Definition sat_name_def: sat_name (SATARule n a read origin hops) = n
End
Definition sat_source_def: sat_source (SATARule n a read origin hops) = a
End
Definition sat_keyed_def:
  sat_keyed (SATARule n a read origin hops) <=> ALL_DISTINCT (MAP sat_index hops)
End
Definition sat_rule_authorized_def:
  sat_rule_authorized methods (SATARule n a read origin hops) <=>
    (read ==> MEM 2 methods) /\ (IS_SOME origin ==> MEM 3 methods) /\
    (hops <> [] ==> MEM 4 methods)
End
Definition sat_authorized_def:
  sat_authorized methods rules <=>
    (rules <> [] ==> MEM 1 methods \/ MEM 0 methods) /\
    EVERY (sat_rule_authorized methods) rules
End
Definition sat_valid_def:
  sat_valid methods rules <=>
    ALL_DISTINCT (MAP sat_name rules) /\ EVERY sat_keyed rules /\ sat_authorized methods rules
End
Definition sat_known_def:
  sat_known rows rules <=> EVERY (λa. MEM a (sd_labels rows)) (MAP sat_source rules)
End
Definition sat_match_def:
  sat_match (actual:num option) grant =
    case grant of NONE => NONE | SOME (old,new) => if actual = SOME old then SOME new else NONE
End
Definition sat_path_def:
  sat_path row (SATAHop i j old new) =
    if ALOOKUP (sd_paths row) j = SOME old then SOME (i,new) else NONE
End
Definition sat_emit_def:
  sat_emit rows (SATARule n a read origin hops) =
    let row = sd_at rows a in
      (n,SDRow (if read then sd_value row else 0) (sat_match (sd_origin row) origin)
               (mapPartial (sat_path row) hops))
End
Definition sat_compile_def: sat_compile rows rules = MAP (sat_emit rows) rules
End
Definition sat_apply_def:
  sat_apply methods rows rules =
    if sat_valid methods rules /\ sat_known rows rules then SOME (sat_compile rows rules)
    else NONE
End

Definition sat_step_query_def: sat_step_query a (SATAHop i j old new) = SDStep a j
End
Definition sat_fields_def:
  sat_fields (SATARule n a read origin hops) =
    (if read then [SDReading a] else []) ++ (if IS_SOME origin then [SDOrigin a] else []) ++
    MAP (sat_step_query a) hops
End
Definition sat_front_def:
  sat_front methods rows rules =
    if MEM 1 methods then MAP (λr. SDMember (sat_source r)) rules
    else sar_slots (MAP sat_source rules) (sd_labels rows)
End
Definition sat_trace_def:
  sat_trace methods rows rules =
    if sat_valid methods rules then
      sat_front methods rows rules ++ (if sat_known rows rules then FLAT (MAP sat_fields rules) else [])
    else []
End

Theorem sat_compile_names:
  sd_labels (sat_compile rows rules) = MAP sat_name rules
Proof Induct_on `rules` >> simp[sat_compile_def,sd_labels_def] >>
  Cases_on `h` >> fs[sat_name_def,sat_emit_def,sat_compile_def,sd_labels_def]
QED

Triviality sat_member_replay:
  EVERY (λq. sd_read left q = sd_read right q) (MAP (λr. SDMember (sat_source r)) rules) ==>
  (sat_known left rules <=> sat_known right rules)
Proof simp[sat_known_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,sd_read_def] >> metis_tac[]
QED
Theorem sat_front_replay:
  EVERY (λq. sd_read left q = sd_read right q) (sat_front methods left rules) ==>
  (sat_known left rules <=> sat_known right rules) /\
  sat_front methods left rules = sat_front methods right rules
Proof
  Cases_on `MEM 1 methods` >> simp[sat_front_def,sat_member_replay] >>
  simp[sat_known_def,sar_slots_agree]
QED

Triviality sat_paths_replay:
  EVERY (λq. sd_read left q = sd_read right q) (MAP (sat_step_query a) hops) ==>
   mapPartial (sat_path (sd_at left a)) hops = mapPartial (sat_path (sd_at right a)) hops
Proof
  simp[EVERY_MEM,MEM_MAP,PULL_EXISTS] >> strip_tac >>
  irule sdc_map_partial_eq >> Cases >> simp[sat_path_def] >> strip_tac >>
  first_x_assum drule >> simp[sat_step_query_def,sd_read_def]
QED
Theorem sat_emit_replay:
  EVERY (λq. sd_read left q = sd_read right q) (sat_fields rule) ==>
  sat_emit left rule = sat_emit right rule
Proof
  Cases_on `rule` >> Cases_on `b` >> Cases_on `o'` >>
  simp[sat_fields_def,sat_emit_def,sd_read_def,sat_match_def,EVERY_APPEND] >>
  metis_tac[sat_paths_replay]
QED

Triviality sat_compile_replay:
  EVERY (λq. sd_read left q = sd_read right q) (FLAT (MAP sat_fields rules)) ==>
  sat_compile left rules = sat_compile right rules
Proof
  Induct_on `rules` >> simp[sat_compile_def,EVERY_APPEND] >> fs[sat_compile_def] >>
  metis_tac[sat_emit_replay]
QED

Theorem sat_replay:
  EVERY (λq. sd_read left q = sd_read right q) (sat_trace methods left rules) ==>
    sat_apply methods left rules = sat_apply methods right rules /\
    sat_trace methods left rules = sat_trace methods right rules
Proof
  Cases_on `sat_valid methods rules` >> simp[sat_trace_def,sat_apply_def] >>
  simp[EVERY_APPEND] >> strip_tac >> drule sat_front_replay >> strip_tac >>
  Cases_on `sat_known left rules` >> fs[] >> metis_tac[sat_compile_replay]
QED

Theorem sat_emitted_indices:
  !hops. MAP FST (mapPartial (sat_path row) hops) =
         MAP sat_index (FILTER (λh. IS_SOME (sat_path row h)) hops)
Proof
  Induct >> simp[] >> Cases_on `h` >>
  Cases_on `ALOOKUP (sd_paths row) n0 = SOME n1` >> simp[sat_path_def,sat_index_def]
QED

Theorem sat_filter_unique:
  !xs. ALL_DISTINCT (MAP f xs) ==> ALL_DISTINCT (MAP f (FILTER P xs))
Proof Induct >> simp[] >> rw[] >> gvs[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Triviality sat_value_bound:
  svw_wf rows ==> sd_value (sd_at rows a) < 5
Proof
  simp[svw_wf_def,EVERY_MEM,sd_at_def] >> strip_tac >>
  Cases_on `ALOOKUP rows a` >> simp[sd_value_def] >> metis_tac[ALOOKUP_MEM,SND]
QED

Theorem sat_apply_wf:
  svw_wf rows /\ sat_apply methods rows rules = SOME child ==> svw_wf child
Proof
  simp[sat_apply_def] >> rw[] >> gvs[] >>
  fs[sat_valid_def] >> simp[svw_wf_def,GSYM sd_labels_def,sat_compile_names] >>
  simp[sat_compile_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  Cases >> simp[sat_emit_def,sd_value_def,sd_paths_def,sat_emitted_indices] >>
  Cases_on `b` >> simp[] >> fs[EVERY_MEM] >> metis_tac[sat_value_bound,sat_filter_unique,sat_keyed_def]
QED
