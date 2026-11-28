Theory sectionAttenuationCompose
Ancestors sectionAttenuation sectionDisclosure list rich_list alist option pair arithmetic

Triviality sac_partial_comp:
  !xs. mapPartial f (mapPartial g xs) = mapPartial (λx. OPTION_BIND (g x) f) xs
Proof Induct >> simp[] >> gen_tac >> Cases_on `g h` >> simp[] >> Cases_on `f x` >> simp[]
QED

Triviality sac_find_missing:
  !xs. ~MEM k (MAP key xs) ==> FIND (λh. key h = k) xs = NONE
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

(* A withheld entry is absent from the published table. Distinct public
   keys ensure that it cannot reveal a later entry under the same name. *)
Triviality sac_partial_lookup:
  !xs. ALL_DISTINCT (MAP key xs) ==>
    ALOOKUP (mapPartial (λx. OPTION_MAP (λv. (key x,v)) (f x)) xs) k =
    OPTION_BIND (FIND (λx. key x = k) xs) f
Proof
  Induct >> simp[FIND_thm] >> gen_tac >> strip_tac >>
  Cases_on `key h = k` >> Cases_on `f h` >> gvs[FIND_thm,sac_find_missing]
QED

Definition sac_origin_def:
  sac_origin NONE second = NONE /\
  sac_origin (SOME (old,middle)) second =
    case second of NONE => NONE
      | SOME (expected,fresh) => if middle = expected then SOME (old,fresh) else NONE
End

Definition sac_hop_def:
  sac_hop first (SATAHop fresh middle expected label) =
    case FIND (λh. sat_index h = middle) first of
      NONE => NONE
    | SOME (SATAHop i j lower upper) =>
        if upper = expected then SOME (SATAHop fresh j lower label) else NONE
End

Definition sac_join_def:
  sac_join (SATARule middle old keep origin paths) (SATARule name source read handleOpt hops) =
    SATARule name old (keep /\ read) (sac_origin origin handleOpt) (mapPartial (sac_hop paths) hops)
End

Definition sac_rule_def:
  sac_rule first child =
    OPTION_MAP (λparent. sac_join parent child)
               (FIND (λr. sat_name r = sat_source child) first)
End

Definition sac_rules_def:
  sac_rules first second = mapPartial (sac_rule first) second
End

Theorem sac_origin_fusion:
  sat_match (sat_match actual first) second = sat_match actual (sac_origin first second)
Proof
  Cases_on `first`
  >- (Cases_on `second` >> simp[sat_match_def,sac_origin_def] >> PairCases_on `x` >> simp[]) >>
  PairCases_on `x` >> Cases_on `second` >> simp[sat_match_def,sac_origin_def] >>
  PairCases_on `x` >> simp[sat_match_def,sac_origin_def] >> rw[] >> gvs[sat_match_def]
QED

Definition sac_label_def:
  sac_label row hop = OPTION_MAP SND (sat_path row hop)
End

Triviality sac_key_label:
  (λh. OPTION_MAP (λv. (sat_index h,v)) (sac_label row h)) = sat_path row
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[sat_index_def,sat_path_def,sac_label_def] >> rw[]
QED

Triviality sac_path_lookup:
  ALL_DISTINCT (MAP sat_index hs) ==>
  ALOOKUP (mapPartial (sat_path row) hs) j =
    OPTION_BIND (FIND (λh. sat_index h = j) hs) (sac_label row)
Proof
  strip_tac >> once_rewrite_tac[GSYM sac_key_label] >>
  irule sac_partial_lookup >> simp[]
QED

Theorem sac_hop_fusion:
  ALL_DISTINCT (MAP sat_index hs) ==>
  sat_path (SDRow value origin (mapPartial (sat_path row) hs)) hop =
    OPTION_BIND (sac_hop hs hop) (sat_path row)
Proof
  strip_tac >> Cases_on `hop` >> rename1 `SATAHop idx j expected label` >>
  simp[sat_path_def,sd_paths_def,sac_hop_def,sac_path_lookup] >>
  Cases_on `FIND (λh. sat_index h = j) hs` >> simp[] >> Cases_on `x` >>
  simp[sac_label_def,sat_path_def] >> rw[] >> gvs[sat_path_def]
QED

Triviality sac_compile_lookup:
  !rs. ALOOKUP (sat_compile rows rs) a =
       OPTION_MAP (λr. SND (sat_emit rows r)) (FIND (λr. sat_name r = a) rs)
Proof
  Induct >> simp[sat_compile_def,FIND_thm] >> Cases >>
  simp[sat_emit_def,sat_name_def] >> rw[] >> fs[sat_compile_def,sat_emit_def]
QED

Theorem sac_join_emit:
  sat_keyed parent /\ sd_at middle (sat_source child) = SND (sat_emit rows parent) ==>
    sat_emit middle child = sat_emit rows (sac_join parent child)
Proof
  Cases_on `parent` >> Cases_on `child` >>
  simp[sat_keyed_def,sat_source_def,sat_emit_def,sac_join_def] >> strip_tac >>
  asm_rewrite_tac[] >> simp[sd_paths_def,sd_value_def,sd_origin_def,sac_origin_fusion,
                            sac_partial_comp] >>
  conj_tac >- (rw[] >> gvs[]) >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,sac_hop_fusion]
QED

Triviality sac_find_source:
  !rs. MEM a (MAP sat_name rs) ==> ?r. FIND (λr. sat_name r = a) rs = SOME r /\ MEM r rs
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem sac_compile_fusion:
  EVERY sat_keyed first /\ sat_known (sat_compile rows first) second ==>
    sat_compile (sat_compile rows first) second = sat_compile rows (sac_rules first second)
Proof
  Induct_on `second` >> simp[sat_compile_def,sat_known_def,sac_rules_def,sat_compile_names] >>
  gen_tac >> strip_tac >>
  `?parent. FIND (λr. sat_name r = sat_source h) first = SOME parent /\ MEM parent first`
     by metis_tac[sac_find_source,sat_compile_names,sat_compile_def] >>
  `sd_at (sat_compile rows first) (sat_source h) = SND (sat_emit rows parent)`
     by simp[sd_at_def,sac_compile_lookup] >>
  `sat_emit (sat_compile rows first) h = sat_emit rows (sac_join parent h)`
     by metis_tac[sac_join_emit,EVERY_MEM] >>
  `sat_known (sat_compile rows first) second` by simp[sat_known_def,sat_compile_names] >>
  fs[sat_compile_def,sac_rule_def,sac_rules_def]
QED

Triviality sac_find_some:
  !xs r. FIND P xs = SOME r ==> MEM r xs /\ P r
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Triviality sac_partial_member:
  !xs. MEM y (mapPartial f xs) <=> ?x. MEM x xs /\ f x = SOME y
Proof Induct >> simp[] >> gen_tac >> Cases_on `f h` >> simp[] >>
  metis_tac[NOT_NONE_SOME,SOME_11]
QED

Triviality sac_distinct_partial:
  (!x y. f x = SOME y ==> childKey y = oldKey x) ==>
  !xs. ALL_DISTINCT (MAP oldKey xs) ==> ALL_DISTINCT (MAP childKey (mapPartial f xs))
Proof
  strip_tac >> Induct >> simp[] >> gen_tac >> Cases_on `f h` >> simp[] >>
  simp[MEM_MAP,sac_partial_member] >> metis_tac[]
QED

Triviality sac_hop_index:
  sac_hop hs hop = SOME fresh ==> sat_index fresh = sat_index hop
Proof
  Cases_on `hop` >> simp[sac_hop_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> Cases_on `x` >> simp[] >> rw[] >> gvs[sat_index_def]
QED

Triviality sac_join_labels[simp]:
  sat_name (sac_join parent child) = sat_name child /\
  sat_source (sac_join parent child) = sat_source parent
Proof Cases_on `parent` >> Cases_on `child` >> simp[sac_join_def,sat_name_def,sat_source_def]
QED

Triviality sac_rule_origin:
  sac_rule first child = SOME fused ==>
    sat_name fused = sat_name child /\
    ?p. MEM p first /\ fused = sac_join p child /\ sat_source fused = sat_source p
Proof
  Cases_on `FIND (λr. sat_name r = sat_source child) first` >> simp[sac_rule_def] >>
  strip_tac >> gvs[] >> metis_tac[sac_find_some]
QED

Triviality sac_join_keyed:
  sat_keyed child ==> sat_keyed (sac_join parent child)
Proof
  Cases_on `parent` >> Cases_on `child` >> simp[sac_join_def,sat_keyed_def] >>
  metis_tac[sac_distinct_partial,sac_hop_index]
QED

Triviality sac_no_hop[simp]:
  sac_hop [] h = NONE
Proof Cases_on `h` >> simp[sac_hop_def,FIND_thm]
QED

Triviality sac_join_authorized:
  sat_rule_authorized methods parent ==>
  sat_rule_authorized methods (sac_join parent child)
Proof
  Cases_on `parent` >> Cases_on `child` >>
  simp[sac_join_def,sat_rule_authorized_def] >>
  Cases_on `o'` >> Cases_on `l = []` >> simp[sac_origin_def] >> metis_tac[]
QED

Theorem sac_fused_valid:
  sat_valid methods first /\ sat_valid childMethods second ==>
    sat_valid methods (sac_rules first second)
Proof
  simp[sat_valid_def,sat_authorized_def,EVERY_MEM,sac_rules_def,sac_partial_member] >>
  strip_tac >> rpt conj_tac
  >- metis_tac[sac_distinct_partial,sac_rule_origin]
  >- metis_tac[sac_rule_origin,sac_join_keyed]
  >- (Cases_on `first = []` >> gvs[sac_rule_def,FIND_thm])
  >> metis_tac[sac_rule_origin,sac_join_authorized]
QED

Theorem sac_fused_known:
  sat_known rows first ==> sat_known rows (sac_rules first second)
Proof
  simp[sat_known_def,EVERY_MEM,MEM_MAP,sac_rules_def,sac_partial_member,PULL_EXISTS] >>
  metis_tac[sac_rule_origin]
QED

(* The two successful admissions may use different installed interfaces.
   Fusing drops unreachable intermediate demands. Therefore we keep their
   validations as premises when comparing the committed output rows. *)
Theorem sac_apply_fusion:
  sat_apply methods rows first = SOME middle /\
  sat_apply childMethods middle second = SOME result ==>
  sat_apply methods rows (sac_rules first second) = SOME result
Proof
  simp[sat_apply_def] >> rpt strip_tac >>
  BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[sac_compile_fusion,sac_fused_valid,sac_fused_known,sat_valid_def]
QED

(* Validation of the second declaration only needs the first declaration's
   roster. Checking both grants before running the fused projection also
   preserves failures due to intermediate fields unused by the final view. *)
Theorem sac_checked_fusion:
  OPTION_BIND (sat_apply methods rows first) (λmiddle. sat_apply childMethods middle second) =
  if sat_valid methods first /\ sat_known rows first /\ sat_valid childMethods second /\
     EVERY (λa. MEM a (MAP sat_name first)) (MAP sat_source second)
  then sat_apply methods rows (sac_rules first second) else NONE
Proof
  `sat_known (sat_compile rows first) second <=>
    EVERY (λa. MEM a (MAP sat_name first)) (MAP sat_source second)`
    by simp[sat_known_def,sat_compile_names] >>
  Cases_on `sat_valid methods first /\ sat_known rows first` >> simp[sat_apply_def] >>
  Cases_on `sat_valid childMethods second /\ sat_known (sat_compile rows first) second` >>
  gvs[] >> metis_tac[sac_compile_fusion,sac_fused_valid,sac_fused_known,sat_valid_def]
QED

Theorem sac_unused_missing_source:
  sat_apply [1] [] [SATARule n a F NONE []] = NONE /\
  sat_apply [1] [] (sac_rules [SATARule n a F NONE []] []) = SOME []
Proof simp[sat_apply_def,sat_valid_def,sat_authorized_def,sat_rule_authorized_def,
           sat_keyed_def,sat_known_def,sat_source_def,sd_labels_def,sac_rules_def,sat_compile_def]
QED
