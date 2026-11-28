Theory sectionDisclosureOrder
Ancestors sectionDisclosureGrant sectionDisclosure sorting list rich_list alist option pair arithmetic

(* Receiver forms give distinct aliases to rows and distinct advertised
   indices to steps within a row. Filtering closed private hops preserves
   these keys, including when every hop in a row is withheld. *)
Definition sdo_index_def:
  sdo_index (SDGrantHop tok off idx label) = idx
End

Definition sdo_grant_keys_def:
  sdo_grant_keys (SDGrant name point reading origin hops) <=>
    ALL_DISTINCT (MAP sdo_index hops)
End

Definition sdo_route_keys_def:
  sdo_route_keys (rows:(num # sd_row) list) <=>
    EVERY (λentry. ALL_DISTINCT (MAP FST (sd_paths (SND entry)))) rows
End

Triviality sdo_emitted_indices:
  !hops. MAP FST (mapPartial (sdc_path supports routes) hops) =
    MAP sdo_index (FILTER (λh. IS_SOME (sdc_path supports routes h)) hops)
Proof
  Induct >> simp[] >> Cases_on `h` >>
  Cases_on `sdc_openable supports routes t n` >> simp[sdc_path_def,sdo_index_def]
QED

Triviality sdo_filter_distinct:
  !xs. ALL_DISTINCT (MAP f xs) ==> ALL_DISTINCT (MAP f (FILTER P xs))
Proof Induct >> simp[] >> rw[] >> gvs[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Theorem sdo_view_unique:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants ==>
  ALL_DISTINCT (sd_labels (sdc_view classes routes grants)) /\
  sdo_route_keys (sdc_view classes routes grants)
Proof
  strip_tac >> conj_tac >- simp[sdc_roster] >>
  fs[EVERY_MEM] >> simp[sdc_view_def,sdo_route_keys_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  Cases >> simp[sdc_emit_def,sd_paths_def,sdo_emitted_indices] >>
  metis_tac[sdo_grant_keys_def,sdo_filter_distinct]
QED

Theorem sdo_lookup_exact:
  ALL_DISTINCT (MAP FST entries) ==>
    (ALOOKUP entries k = SOME v <=> MEM (k,v) entries)
Proof metis_tac[ALOOKUP_MEM,ALOOKUP_ALL_DISTINCT_MEM]
QED

Theorem sdo_granted_at:
  ALL_DISTINCT (MAP sdc_name grants) /\ MEM grant grants ==>
  sd_at (sdc_view classes routes grants) (sdc_name grant) =
    SND (sdc_emit classes routes grant)
Proof
  strip_tac >>
  `FST (sdc_emit classes routes grant) = sdc_name grant`
    by (Cases_on `grant` >> simp[sdc_emit_def,sdc_name_def]) >>
  `MEM (sdc_emit classes routes grant) (sdc_view classes routes grants)`
    by (simp[sdc_view_def,MEM_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP FST (sdc_view classes routes grants))` by metis_tac[sd_labels_def,sdc_roster] >>
  `ALOOKUP (sdc_view classes routes grants) (sdc_name grant) =
       SOME (SND (sdc_emit classes routes grant))`
    by (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[] >>
        metis_tac[pairTheory.PAIR]) >>
  simp[sd_at_def]
QED

Triviality sdo_partial_mem:
  !xs. MEM y (mapPartial f xs) <=> ?x. MEM x xs /\ f x = SOME y
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[NOT_NONE_SOME,SOME_11]
QED

Triviality sdo_injective:
  !xs x y. ALL_DISTINCT (MAP key xs) /\ MEM x xs /\ MEM y xs /\ key x = key y ==> x = y
Proof Induct >> simp[MEM_MAP] >> metis_tac[]
QED

Triviality sdo_path_pairs:
  sdc_path supports routes hop = SOME (i,k) <=>
  ?tok off. hop = SDGrantHop tok off i k /\ sdc_openable supports routes tok off
Proof Cases_on `hop` >> rw[sdc_path_def] >> metis_tac[]
QED

Theorem sdo_unadvertised_step:
  ~MEM idx (MAP sdo_index hops) ==>
  ALOOKUP (mapPartial (sdc_path supports routes) hops) idx = NONE
Proof pure_rewrite_tac[ALOOKUP_NONE,sdo_emitted_indices] >> simp[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Theorem sdo_granted_step:
  ALL_DISTINCT (MAP sdo_index hops) /\ MEM (SDGrantHop tok off idx label) hops ==>
  ALOOKUP (mapPartial (sdc_path supports routes) hops) idx =
    if sdc_openable supports routes tok off then SOME label else NONE
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST (mapPartial (sdc_path supports routes) hops))`
    by simp[sdo_emitted_indices,sdo_filter_distinct] >>
  `!other k. MEM other hops /\ sdc_path supports routes other = SOME (idx,k) ==>
       other = SDGrantHop tok off idx label /\ k = label` by
    (simp[sdo_path_pairs,PULL_EXISTS] >>
     metis_tac[sdo_injective,sdo_index_def,sdc_hop_11]) >>
  Cases_on `sdc_openable supports routes tok off` >> simp[]
  >- (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[sdo_partial_mem] >>
      qexists_tac `SDGrantHop tok off idx label` >> simp[sdc_path_def]) >>
  Cases_on `ALOOKUP (mapPartial (sdc_path supports routes) hops) idx` >>
  simp[] >> metis_tac[ALOOKUP_MEM,sdo_partial_mem,sdo_path_pairs,sdc_hop_11]
QED

(* A successful dictionary read is precisely a pair in the advertised
   route list of the row with this alias. The default row has no routes. *)
Theorem sdo_step_dictionary:
  ALL_DISTINCT (sd_labels rows) /\ sdo_route_keys rows ==>
  (sd_read rows (SDStep a i) = SDLocal T label <=>
    ?row. MEM (a,row) rows /\ MEM (i,label) (sd_paths row))
Proof
  strip_tac >> simp[sd_read_def,sd_at_def] >> Cases_on `ALOOKUP rows a`
  >- (simp[sd_paths_def,ALOOKUP_def,sd_local_def] >>
      metis_tac[sdo_lookup_exact,sd_labels_def,NOT_NONE_SOME]) >>
  simp[] >>
  `!r. MEM (a,r) rows <=> r = x`
    by metis_tac[sdo_lookup_exact,sd_labels_def,SOME_11] >>
  `ALL_DISTINCT (MAP FST (sd_paths x))`
    by (fs[sdo_route_keys_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]) >>
  Cases_on `ALOOKUP (sd_paths x) i` >> simp[sd_local_def] >>
  metis_tac[sdo_lookup_exact,NOT_NONE_SOME,SOME_11]
QED

Triviality sdo_perm_lookup:
  ALL_DISTINCT (MAP FST xs) /\ PERM xs ys ==> ALOOKUP xs k = ALOOKUP ys k
Proof
  strip_tac >> `ALL_DISTINCT (MAP FST ys)` by metis_tac[PERM_MAP,ALL_DISTINCT_PERM] >>
  Cases_on `ALOOKUP xs k` >> Cases_on `ALOOKUP ys k` >>
  metis_tac[sdo_lookup_exact,PERM_MEM_EQ,NOT_NONE_SOME,SOME_11]
QED

Definition sdo_reorder_def:
  sdo_reorder arrange (a,SDRow v h steps) = (a,SDRow v h (arrange a steps))
End

Triviality sdo_at_cons:
  sd_at ((k,row)::rows) a = if k = a then row else sd_at rows a
Proof rw[sd_at_def,ALOOKUP_def]
QED

Triviality sdo_keys_cons:
  sdo_route_keys ((k,row)::rows) <=>
  ALL_DISTINCT (MAP FST (sd_paths row)) /\ sdo_route_keys rows
Proof simp[sdo_route_keys_def]
QED

Triviality sdo_labels_cons:
  sd_labels ((k,row)::rows) = k :: sd_labels rows
Proof simp[sd_labels_def]
QED

Triviality sdo_reordered_at:
  (!k steps. PERM steps (arrange k steps)) ==>
  !rows. sdo_route_keys rows ==>
    sd_labels (MAP (sdo_reorder arrange) rows) = sd_labels rows /\
    !a. sd_row_equal (sd_at (MAP (sdo_reorder arrange) rows) a) (sd_at rows a)
Proof
  strip_tac >> Induct
  >- simp[sd_labels_def,sd_at_def,ALOOKUP_def,sd_row_equal_def] >>
  gen_tac >> PairCases_on `h` >> Cases_on `h1` >>
  simp[sdo_keys_cons,sdo_labels_cons,sdo_reorder_def,sd_paths_def,sdo_at_cons] >>
  strip_tac >> gen_tac >> IF_CASES_TAC >> simp[] >>
  simp[sd_row_equal_def,sd_value_def,sd_origin_def,sd_paths_def] >> metis_tac[sdo_perm_lookup]
QED

Theorem sdo_reorder_reads:
  sdo_route_keys rows /\ (!a steps. PERM steps (arrange a steps)) ==>
    !q. sd_read (MAP (sdo_reorder arrange) rows) q = sd_read rows q
Proof simp[sd_public_equal,sd_equal_def] >> metis_tac[sdo_reordered_at]
QED

Theorem sdo_sort_reads:
  sdo_route_keys rows ==>
  !q. sd_read (MAP (sdo_reorder (λa. QSORT (λx y. FST x <= FST y))) rows) q =
      sd_read rows q
Proof strip_tac >> irule sdo_reorder_reads >> simp[QSORT_PERM]
QED
