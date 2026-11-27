Theory observerRepair
Ancestors
  foliationClock fiberEvidence list pair option arithmetic pred_set

(* A row carries the event and fiber IDs followed by its semantic demand.
   Default projections are total, including on malformed untrusted packets.
   Admission checks *all* row lengths and the whole catalog before selection. *)
Definition catalog_id_def:
  catalog_id ([]:num list) = 0n /\ catalog_id (x::xs) = x
End

Definition catalog_group_def:
  catalog_group (id::g::xs:num list) = g /\
  catalog_group [] = 0n /\ catalog_group [x] = 0n
End

Definition catalog_ok_def:
  catalog_ok (ranks:(num # num) list) (rows:num list list) =
  (unique_clock (MAP (\r. (catalog_id r,0n)) rows) /\
   EVERY (\r. LENGTH r = 7 /\ MEM (catalog_id r) (MAP FST ranks)) rows /\
   EVERY (\p. MEM (FST p) (MAP catalog_id rows)) ranks)
End

Definition rank_selected_def:
  rank_selected leaf level (ranks:(num # num) list) id =
    case rank_of id ranks of NONE => F | SOME n =>
      if leaf then n = level else n <= level
End

Definition selected_row_def:
  selected_row leaf level group ranks row =
    (catalog_group row = group /\ rank_selected leaf level ranks (catalog_id row))
End

Definition view_members_def:
  view_members leaf level group ranks edges rows =
    if valid_clock ranks edges /\ catalog_ok ranks rows then
      SOME (FILTER (selected_row leaf level group ranks) rows)
    else NONE
End

Theorem catalog_ok_exact:
  catalog_ok ranks rows <=>
    EVERY (\r. LENGTH r = 7) rows /\ ALL_DISTINCT (MAP catalog_id rows) /\
    set (MAP FST ranks) = set (MAP catalog_id rows)
Proof
  simp[catalog_ok_def,unique_clock_iff,MAP_MAP_o,combinTheory.o_DEF,EVERY_MEM,
       EXTENSION,MEM_MAP] >> metis_tac[]
QED

Theorem rank_selected_exact:
  rank_selected leaf level ranks id <=>
    ?n. rank_of id ranks = SOME n /\ (if leaf then n = level else n <= level)
Proof
  Cases_on `rank_of id ranks` >> simp[rank_selected_def]
QED

Theorem selected_cut_membership:
  valid_clock ranks edges ==>
  (rank_selected F level ranks id <=> MEM id (clock_cut level ranks))
Proof
  simp[rank_selected_exact] >> metis_tac[valid_cut_member]
QED

Theorem checked_members_exact:
  view_members leaf level group ranks edges rows = SOME members ==>
  (!r. MEM r members <=>
       MEM r rows /\ catalog_group r = group /\
       ?n. rank_of (catalog_id r) ranks = SOME n /\
           (if leaf then n = level else n <= level))
Proof
  rw[view_members_def] >> gvs[MEM_FILTER,selected_row_def,rank_selected_exact] >>
  metis_tac[]
QED

Theorem view_admission_exact:
  IS_SOME (view_members leaf level group ranks edges rows) <=>
    valid_clock ranks edges /\ catalog_ok ranks rows
Proof
  rw[view_members_def]
QED

Theorem current_missing_exact:
  view_members leaf level group ranks edges rows = SOME members ==>
  (MEM d (missing_demands (MAP (DROP 2) members) facts) <=>
   (?r n. MEM r rows /\ catalog_group r = group /\
      rank_of (catalog_id r) ranks = SOME n /\
      (if leaf then n = level else n <= level) /\ DROP 2 r = d) /\
    ~(?e. MEM e facts /\ matches_demand d e))
Proof
  strip_tac >> drule checked_members_exact >>
  simp[missing_demands_def,MEM_FILTER,MEM_MAP,support_lookup,has_support_def] >>
  metis_tac[]
QED

(* A previously cited witness is usable for the same semantic demand at the
   new clock exactly when an admitted member now contributes that demand.
   Two distinct events may deliberately ask for the same semantic fact. *)
Theorem receipt_survives_change_of_foliation:
  MEM e facts /\ matches_demand d e /\
  view_members leaf level group ranks edges rows = SOME members ==>
  (live_witness matches_demand (set (facts ++ learned)) (set (MAP (DROP 2) members)) d e <=>
   ?r n. MEM r rows /\ catalog_group r = group /\
      rank_of (catalog_id r) ranks = SOME n /\
      (if leaf then n = level else n <= level) /\ DROP 2 r = d)
Proof
  strip_tac >> drule checked_members_exact >>
  simp[live_witness_def,MEM_MAP] >> metis_tac[]
QED

(* Reuse the unresolved survivors of the first checked view, compare new
   members against old evidence, and discharge with any intervening facts.
   This works when clocks give incomparable cuts or overlapping demands. *)
Theorem changed_view_repair:
  view_members leaf1 level1 group1 ranks1 edges1 rows1 = SOME old /\
  view_members leaf2 level2 group2 ranks2 edges2 rows2 = SOME fresh ==>
  advance_residual matches_demand (set facts) (set learned)
    (set (MAP (DROP 2) old)) (set (MAP (DROP 2) fresh))
    (set (missing_demands (MAP (DROP 2) old) facts)) =
  set (missing_demands (MAP (DROP 2) fresh) (facts ++ learned))
Proof
  simp[missing_demands_residual,repair_equals_recompute,LIST_TO_SET_APPEND]
QED
