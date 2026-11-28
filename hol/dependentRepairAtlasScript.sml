Theory dependentRepairAtlas
Ancestors
  dependentRepairComposition dependentRepairSupport dependentRepairWorker
  dependentFrameRunLaws dependentFrame frontierNative list pair pred_set option

(* A bundle is a list of (frame call, archived output) pairs. A required
   group offers alternative whole bundles: all calls in the chosen bundle
   must recover their concrete checked results. Each diagram edge is also
   guarded by a bundle; an observable identification becomes active only
   after its receiver can revalidate all of those calls. *)
Definition dra_ground_def:
  dra_ground bundle = FLAT (MAP (drw_need o FST) bundle)
End

Definition dra_replay_def:
  dra_replay fs bundle <=> EVERY (λ(q,out). drw_native fs q = out) bundle
End

Theorem dra_replay_exact:
  EVERY drw_attested bundle ==>
  (dra_replay fs bundle <=> set (dra_ground bundle) SUBSET set fs)
Proof
  Induct_on `bundle` >- simp[dra_replay_def,dra_ground_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[dra_replay_def,dra_ground_def] >>
  fs[dra_replay_def,dra_ground_def] >> metis_tac[drw_native_recheck]
QED

Definition dra_obligations_def:
  dra_obligations test groups <=> EVERY (EXISTS test) groups
End

Definition dra_edges_def:
  dra_edges test guarded = MAP FST (FILTER (λrow. test (SND row)) guarded)
End

Definition dra_ready_def:
  dra_ready test required gated anchors <=>
    dra_obligations test required /\ drp_check (dra_edges test gated) anchors = NONE
End

Definition dra_wf_def:
  dra_wf required gated <=>
    EVERY (EVERY (EVERY drw_attested)) required /\
    EVERY (λrow. EVERY drw_attested (SND row)) gated
End

Theorem dra_edges_mem:
  MEM e (dra_edges test gated) <=> ?b. MEM (e,b) gated /\ test b
Proof simp[dra_edges_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem dra_obligations_cong:
  (!g b. MEM g gs /\ MEM b g ==> (f b <=> h b)) ==>
  (dra_obligations f gs <=> dra_obligations h gs)
Proof simp[dra_obligations_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem dra_edges_cong:
  (!e b. MEM (e,b) gated ==> (f b <=> h b)) ==>
  dra_edges f gated = dra_edges h gated
Proof
  Induct_on `gated` >> simp[dra_edges_def] >> gen_tac >> PairCases_on `h'` >>
  simp[] >> strip_tac >> Cases_on `h h'1` >> simp[] >>
  fs[dra_edges_def] >> metis_tac[]
QED

Definition dra_support_def:
  dra_support A b <=> set (dra_ground b) SUBSET A
End

Theorem dra_native_views:
  dra_wf req atlas ==>
  (dra_obligations (dra_replay fs) req <=> dra_obligations (dra_support (set fs)) req) /\
  dra_edges (dra_replay fs) atlas = dra_edges (dra_support (set fs)) atlas
Proof
  strip_tac >> conj_tac
  >- (irule dra_obligations_cong >> rpt strip_tac >> simp[dra_support_def] >>
      irule dra_replay_exact >> fs[dra_wf_def,EVERY_MEM] >> metis_tac[]) >>
  irule dra_edges_cong >> rpt strip_tac >> simp[dra_support_def] >> irule dra_replay_exact >>
  fs[dra_wf_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

(* Views are covariant in the cut's positive evidence; coherence of an old
   coloring therefore goes in the opposite direction. *)
Definition dra_positive_def:
  dra_positive req A <=> dra_obligations (dra_support A) req
End

Definition dra_collision_def:
  dra_collision atlas anchors A <=> drp_check (dra_edges (dra_support A) atlas) anchors <> NONE
End

Theorem dra_positive_up:
  drs_up U (dra_positive req)
Proof
  simp[drs_up_def,dra_positive_def,dra_obligations_def,EVERY_MEM,EXISTS_MEM,
       dra_support_def] >> metis_tac[SUBSET_TRANS]
QED

Theorem dra_restrict_graph:
  (!e. MEM e small ==> MEM e big) /\ drp_holds big anchors f ==> drp_holds small anchors f
Proof simp[drp_holds_def,drp_law_def] >> metis_tac[]
QED

Theorem dra_collision_up:
  drs_up U (dra_collision atlas anchors)
Proof
  simp[drs_up_def,dra_collision_def,GSYM drp_realize] >> rpt strip_tac >>
  `!e. MEM e (dra_edges (dra_support x) atlas) ==> MEM e (dra_edges (dra_support y) atlas)`
    by (simp[dra_edges_mem,dra_support_def] >> metis_tac[SUBSET_TRANS]) >>
  metis_tac[dra_restrict_graph]
QED

Theorem dra_native_rep:
  dra_wf req atlas ==>
  drs_rep U (λfs. dra_obligations (dra_replay fs) req) (dra_positive req) /\
  drs_rep U (λfs. drp_check (dra_edges (dra_replay fs) atlas) anchors <> NONE)
            (dra_collision atlas anchors)
Proof
  simp[drs_rep_def,dra_positive_def,dra_collision_def] >> metis_tac[dra_native_views]
QED

(* Exact decision at a receiving cut, including which receipt was used and
   which cuts/ports/clock marks the selected continuation actually returned. *)
Theorem dra_native_exact:
  dra_wf req atlas ==>
  (dra_ready (dra_replay fs) req atlas anchors <=>
   dra_positive req (set fs) /\ ~dra_collision atlas anchors (set fs))
Proof
  simp[dra_ready_def,dra_positive_def,dra_collision_def] >> metis_tac[dra_native_views]
QED

Definition dra_supports_def:
  dra_supports inventory req = drs_bundles (drs_supports
    (λfs. dra_obligations (dra_replay fs) req) inventory)
End

Definition dra_conflicts_def:
  dra_conflicts inventory atlas anchors = drs_bundles (drs_supports
    (λfs. drp_check (dra_edges (dra_replay fs) atlas) anchors <> NONE) inventory)
End

Theorem dra_interval:
  dra_wf req atlas /\ set fs SUBSET set inventory ==>
  (dra_ready (dra_replay fs) req atlas anchors <=>
   (?s. s IN dra_supports inventory req /\ s SUBSET set fs) /\
   (!b. b IN dra_conflicts inventory atlas anchors ==> ~(b SUBSET set fs)))
Proof
  strip_tac >> simp[dra_native_exact,dra_supports_def,dra_conflicts_def] >>
  metis_tac[drs_add_exact,dra_native_rep,dra_positive_up,dra_collision_up]
QED

Definition dra_good_def:
  dra_good req atlas anchors A <=> dra_positive req A /\ ~dra_collision atlas anchors A
End

(* Negative constraints are inherited on smaller subsets. Consequently all
   minimal working additions are already minimal positive repairs. Filtering
   those against the collision check is complete, even if adding a *different*
   fact to a working receiver would invalidate every compatible predicate. *)
Theorem dra_min_cut:
  drs_min U (dra_good req atlas anchors) d <=>
  drs_min U (dra_positive req) d /\ ~dra_collision atlas anchors d
Proof
  simp[drs_min_def,dra_good_def] >>
  metis_tac[dra_collision_up,drs_up_def,PSUBSET_DEF,SUBSET_REFL]
QED

Theorem dra_min_addition:
  drs_min U (λd. dra_good req atlas anchors (kept UNION d)) delta <=>
  drs_min U (λd. dra_positive req (kept UNION d)) delta /\
  ~dra_collision atlas anchors (kept UNION delta)
Proof
  simp[drs_min_def,dra_good_def] >>
  `!s d. s PSUBSET d ==> kept UNION s SUBSET kept UNION d` by
    (simp[PSUBSET_DEF,SUBSET_DEF] >> metis_tac[]) >>
  metis_tac[dra_collision_up,drs_up_def,SUBSET_REFL]
QED

Definition dra_repairs_def:
  dra_repairs inventory kept req atlas anchors =
    FILTER (λd. drp_check (dra_edges (dra_replay (kept ++ d)) atlas) anchors = NONE)
      (drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept)
End

Theorem dra_repair_exact:
  dra_wf req atlas /\ set kept SUBSET set inventory ==>
  (delta IN drs_bundles (dra_repairs inventory kept req atlas anchors) <=>
   drs_min (set inventory DIFF set kept)
           (λd. dra_good req atlas anchors (set kept UNION d)) delta)
Proof
  strip_tac >> simp[dra_min_addition,dra_repairs_def] >>
  `delta IN drs_bundles (drs_repairs (λfs. dra_obligations (dra_replay fs) req) inventory kept) <=>
   drs_min (set inventory DIFF set kept) (λd. dra_positive req (set kept UNION d)) delta`
   by metis_tac[drs_repairs_exact,dra_native_rep,dra_positive_up] >>
  `!d. drp_check (dra_edges (dra_replay (kept ++ d)) atlas) anchors = NONE <=>
      ~dra_collision atlas anchors (set kept UNION set d)`
    by metis_tac[dra_native_views,dra_collision_def,LIST_TO_SET_APPEND] >>
  fs[drs_bundles_def,IN_IMAGE,MEM_FILTER] >> metis_tac[]
QED
