Theory sectionAttenuationGrants
Ancestors sectionAttenuation sectionDisclosure sectionDisclosureOrder list rich_list alist option pair

Triviality sag_mem:
  !xs. MEM y (mapPartial f xs) <=> ?x. MEM x xs /\ f x = SOME y
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[NOT_NONE_SOME,SOME_11]
QED
Triviality sag_path:
  sat_path row h = SOME (i,l) <=>
   ?j old. h = SATAHop i j old l /\ ALOOKUP (sd_paths row) j = SOME old
Proof Cases_on `h` >> rw[sat_path_def] >> metis_tac[]
QED

Theorem sag_route:
  ALL_DISTINCT (MAP sat_index hops) ==>
  (ALOOKUP (mapPartial (sat_path row) hops) i = SOME label <=>
   ?j old. MEM (SATAHop i j old label) hops /\ ALOOKUP (sd_paths row) j = SOME old)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST (mapPartial (sat_path row) hops))`
     by simp[sat_emitted_indices,sat_filter_unique] >>
  simp[sdo_lookup_exact,sag_mem,sag_path] >> metis_tac[]
QED

Theorem sag_aliases:
  sat_apply methods rows rules = SOME child ==>
  sd_labels child = MAP sat_name rules /\ !g. MEM g rules ==> MEM (sat_source g) (sd_labels rows)
Proof
  simp[sat_apply_def] >> rw[] >> fs[sat_compile_names,sat_known_def,EVERY_MEM,MEM_MAP,PULL_EXISTS]
QED

Theorem sag_bound_row:
  sat_apply methods rows rules = SOME child /\ MEM rule rules ==>
  sd_at child (sat_name rule) = SND (sat_emit rows rule)
Proof
  simp[sat_apply_def] >> rw[] >> gvs[] >>
  `FST (sat_emit rows rule) = sat_name rule`
    by (Cases_on `rule` >> simp[sat_name_def,sat_emit_def]) >>
  `MEM (sat_emit rows rule) (sat_compile rows rules)`
    by (simp[sat_compile_def,MEM_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP FST (sat_compile rows rules))`
    by metis_tac[sat_valid_def,sat_compile_names,sd_labels_def] >>
  `ALOOKUP (sat_compile rows rules) (sat_name rule) = SOME (SND (sat_emit rows rule))`
    by (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[] >> metis_tac[PAIR]) >>
  simp[sd_at_def]
QED

Theorem sag_match:
  sat_match actual grant = SOME label <=>
  ?old. grant = SOME (old,label) /\ actual = SOME old
Proof
  Cases_on `grant` >> simp[sat_match_def] >> PairCases_on `x` >>
  rw[] >> metis_tac[]
QED

(* Every positive child answer names the parent observation that justified
   it, including the particular sparse index and expected source label. *)
Theorem sag_child_reads:
  sat_apply methods rows rules = SOME child /\ MEM (SATARule n a read origin hops) rules ==>
  (sd_read child (SDReading n) = if read then sd_read rows (SDReading a) else SDNat 0) /\
  (!label. sd_read child (SDOrigin n) = SDLocal T label <=>
       ?old. origin = SOME (old,label) /\ sd_read rows (SDOrigin a) = SDLocal T old) /\
  (!i label. sd_read child (SDStep n i) = SDLocal T label <=>
       ?j old. MEM (SATAHop i j old label) hops /\ sd_read rows (SDStep a j) = SDLocal T old)
Proof
  strip_tac >>
  `sd_at child n = SND (sat_emit rows (SATARule n a read origin hops))`
    by metis_tac[sag_bound_row,sat_name_def] >>
  `ALL_DISTINCT (MAP sat_index hops)` by
    (Cases_on `sat_valid methods rules` >> fs[sat_apply_def,sat_valid_def,EVERY_MEM] >>
     metis_tac[sat_keyed_def]) >>
  simp[sd_read_def,sat_emit_def,sd_value_def,sd_origin_def,sd_paths_def,
       GSYM (CONJUNCT2 sd_local_def),sag_match,sag_route] >>
  Cases_on `read` >> simp[]
QED
