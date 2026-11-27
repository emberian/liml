Theory clockClass
Ancestors
  observerRepair foliationClock list option relation

(* A class belongs to a visible event. Checking the anchor in the selected
   group first prevents a hidden event from lending its rank to that group. *)
Definition anchor_class_def:
  anchor_class anchor ranks selected =
    if MEM anchor (MAP catalog_id selected) then
      FILTER (\r. rank_of (catalog_id r) ranks = rank_of anchor ranks) selected
    else []
End

Definition clock_class_def:
  clock_class anchor leaf level grp ranks edges rows =
    OPTION_MAP (anchor_class anchor ranks) (view_members leaf level grp ranks edges rows)
End

Theorem anchor_class_exact:
  MEM r (anchor_class anchor ranks selected) <=>
    MEM anchor (MAP catalog_id selected) /\ MEM r selected /\
    rank_of (catalog_id r) ranks = rank_of anchor ranks
Proof
  rw[anchor_class_def,MEM_FILTER] >> metis_tac[]
QED

Theorem clock_class_admission:
  IS_SOME (clock_class anchor leaf level grp ranks edges rows) <=>
    valid_clock ranks edges /\ catalog_ok ranks rows
Proof
  rw[clock_class_def,view_members_def] >> simp[]
QED

Theorem clock_class_projection:
  view_members leaf level grp ranks edges rows = SOME selected ==>
  clock_class anchor leaf level grp ranks edges rows =
    SOME (anchor_class anchor ranks selected)
Proof
  simp[clock_class_def]
QED

(* Recover a class directly from catalog membership and the grading.
   Ordered projection is given by anchor_class_def's FILTER. *)
Theorem clock_class_exact:
  clock_class anchor leaf level grp ranks edges rows = SOME members ==>
  (MEM r members <=>
    MEM r rows /\ catalog_group r = grp /\
    (?a. MEM a rows /\ catalog_group a = grp /\ catalog_id a = anchor) /\
    ?t. rank_of anchor ranks = SOME t /\ rank_of (catalog_id r) ranks = SOME t /\
        (if leaf then t = level else t <= level))
Proof
  Cases_on `view_members leaf level grp ranks edges rows` >>
  simp[clock_class_def] >> strip_tac >> gvs[anchor_class_exact,MEM_MAP] >>
  drule checked_members_exact >> simp[] >> metis_tac[]
QED

Theorem class_members_are_concurrent:
  clock_class anchor leaf level grp ranks edges rows = SOME members /\
  MEM x members /\ MEM y members ==>
  ~TC (\a b. MEM (a,b) edges) (catalog_id x) (catalog_id y)
Proof
  strip_tac >>
  `valid_clock ranks edges` by metis_tac[clock_class_admission,IS_SOME_DEF] >>
  imp_res_tac clock_class_exact >>
  metis_tac[same_leaf_concurrent,SOME_11]
QED

(* Two independent consumers of one source. Both projections cover the
   entire group at cutoff 2, but reranking its second consumer onto the
   first one's leaf makes their observer require a common answer. *)
Theorem same_cut_new_class:
  let edges = [(0,1);(0,2)] in
  let old = [(0,0);(1,1);(2,2)] in
  let fresh = [(0,0);(1,1);(2,1)] in
  let src = [0;0;7;8;9;10;11] in
  let a = [1;6;7;8;9;12;13] in
  let b = [2;6;7;8;9;14;15] in
  let rows = [src;a;b] in
    clock_cut 2 old = clock_cut 2 fresh /\
    view_members F 2 6 old edges rows = SOME [a;b] /\
    view_members F 2 6 fresh edges rows = SOME [a;b] /\
    clock_class 1 F 2 6 old edges rows = SOME [a] /\
    clock_class 1 F 2 6 fresh edges rows = SOME [a;b]
Proof
  EVAL_TAC
QED
