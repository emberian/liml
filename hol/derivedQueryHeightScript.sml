Theory derivedQueryHeight
Ancestors
  derivedQueryDag derivedQueryCitation derivedQueryFixedPoint derivedQueryLexical
  frontierObservation frontierReplay list rich_list option pair arithmetic

(* A primitive conclusion is available at stage zero. A resident spends one
   stage opening its body, even when it terminates without requesting children.
   Height counts nested resident invocations, not the number of calls made. *)
Definition qh_height_def:
  qh_height prim (QCNode s origin kids) =
    (if prim s then 0 else SUC (qh_maximum prim kids)) /\
  qh_maximum prim [] = 0 /\
  qh_maximum prim (kid::kids) = MAX (qh_height prim kid) (qh_maximum prim kids)
End

Theorem qh_maximum_rows:
  !kids. qh_maximum prim kids = MAX_LIST (MAP (qh_height prim) kids)
Proof Induct >> simp[qh_height_def]
QED

Triviality qh_maximum_bound:
  !kids n. qh_maximum prim kids <= n <=> EVERY (λt. qh_height prim t <= n) kids
Proof Induct >> simp[qh_height_def]
QED

(* 'pin' checks the complete primitive statement and its origin against the
   chosen cut. 'body' can inspect every ordered child, including proof IDs. *)
Definition qh_good_def:
  (qh_good prim pin body (QCNode s origin kids) <=>
    if prim s then kids = [] /\ pin s origin
    else origin = [] /\ body s kids /\ qh_good_list prim pin body kids) /\
  (qh_good_list prim pin body [] <=> T) /\
  (qh_good_list prim pin body (kid::kids) <=>
    qh_good prim pin body kid /\ qh_good_list prim pin body kids)
End

Triviality qh_good_every:
  !kids. qh_good_list prim pin body kids <=> EVERY (qh_good prim pin body) kids
Proof Induct >> simp[qh_good_def]
QED

Definition qh_at_def:
  (qh_at prim pin body 0 (QCNode s origin kids) <=>
    prim s /\ kids = [] /\ pin s origin) /\
  (qh_at prim pin body (SUC n) (QCNode s origin kids) <=>
    if prim s then kids = [] /\ pin s origin
    else origin = [] /\ body s kids /\ EVERY (qh_at prim pin body n) kids)
End

Theorem qh_exact:
  !n t. qh_at prim pin body n t <=>
    qh_good prim pin body t /\ qh_height prim t <= n
Proof
  Induct >> Cases_on `t` >>
  simp[qh_at_def,qh_good_def,qh_height_def,qh_good_every,qh_maximum_bound,EVERY_MEM] >>
  rw[] >> simp[qh_maximum_bound,EVERY_MEM] >> metis_tac[]
QED

Theorem qh_first_stage:
  qh_good prim pin body t ==>
    qh_at prim pin body (qh_height prim t) t /\
    (!n. n < qh_height prim t ==> ~qh_at prim pin body n t) /\
    (!n. qh_height prim t <= n ==> qh_at prim pin body n t)
Proof simp[qh_exact]
QED

(* open_certificate folds numeric heights directly over earlier positions.
   This pass neither materializes the trees nor uses a hash lookup. qd_load
   establishes index bounds independently on the same rows. *)
Definition qh_append_def:
  qh_append prim hs (s,origin:num list,ids:num list) =
    hs ++ [if prim s then 0 else SUC (MAX_LIST (MAP (λj. EL j hs) ids))]
End

Definition qh_fold_def:
  qh_fold prim hs [] = hs /\
  qh_fold prim hs (r::rs) = qh_fold prim (qh_append prim hs r) rs
End

Definition qh_depths_def:
  qh_depths prim rows = MAP (λr. qh_height prim (FST r)) rows
End

Triviality qh_selected:
  !ids. EVERY (λj. j < LENGTH prior) ids ==>
     MAP (qh_height prim) (MAP (λj. FST (EL j prior)) ids) =
     MAP (λj. EL j (qh_depths prim prior)) ids
Proof Induct >> simp[qh_depths_def,EL_MAP]
QED

Triviality qh_append_exact:
  qd_add tag pool prior row = SOME more ==>
    qh_depths prim more = qh_append prim (qh_depths prim prior) row
Proof
  PairCases_on `row` >> simp[qd_add_def,qh_append_def] >> strip_tac >> gvs[] >>
  `MAP (qh_height prim) (MAP (λj. FST (EL j prior)) row2) =
    MAP (λj. EL j (qh_depths prim prior)) row2` by metis_tac[qh_selected] >>
  simp[qh_depths_def,qh_height_def,qh_maximum_rows] >> gvs[qh_depths_def]
QED

Theorem qh_dag_heights:
  !rows prior out. qd_load tag pool prior rows = SOME out ==>
    qh_depths prim out = qh_fold prim (qh_depths prim prior) rows
Proof
  Induct >> simp[qd_load_def,qh_fold_def] >> rpt gen_tac >>
  Cases_on `qd_add tag pool prior h` >> simp[] >> strip_tac >>
  metis_tac[qh_append_exact]
QED

Theorem qh_dag_minimum:
  qd_load tag pool [] rows = SOME out /\ j < LENGTH out /\
  EL j out = (t,i) /\ qh_good prim pin body t ==>
  (qh_at prim pin body n t <=> EL j (qh_fold prim [] rows) <= n)
Proof
  strip_tac >>
  qspecl_then [`rows`,`[]`,`out`] mp_tac
    (Q.INST [`prim` |-> `prim`,`tag` |-> `tag`,`pool` |-> `pool`] qh_dag_heights) >>
  simp[qh_depths_def] >> disch_then (SUBST1_TAC o SYM) >>
  simp[qh_exact,EL_MAP]
QED
