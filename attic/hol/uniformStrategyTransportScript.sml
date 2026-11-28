Theory uniformStrategyTransport
Ancestors
  uniformStrategy list option pair combin

(* Change which histories a resident can distinguish and add adversarial
   contexts. Work on the retained cover of partial strategies directly;
   the constructor tree that generated it need no longer be present. *)
Definition us_rows_hold_def:
  us_rows_hold f rows <=> ?row. MEM row rows /\ us_matches f row
End
Definition us_relabel_row_def:
  us_relabel_row (chart:num -> num) (row:(num # num)list) =
    MAP (λ(k,a). (chart k,a)) row
End
Definition us_regraft_def:
  us_regraft chart archived added =
    us_product (MAP (us_relabel_row chart) archived) added
End

Theorem us_relabel_matches:
  !row. us_matches f (us_relabel_row chart row) = us_matches (f o chart) row
Proof
  Induct >> simp[us_matches_def,us_relabel_row_def] >>
  gen_tac >> PairCases_on `h` >> fs[us_matches_def,us_relabel_row_def]
QED

Theorem us_regraft_exact:
  us_rows_hold f (us_regraft chart archived added) <=>
    us_rows_hold (f o chart) archived /\ us_rows_hold f added
Proof
  simp[us_rows_hold_def,us_regraft_def,us_mem_product,MEM_MAP] >>
  metis_tac[us_merge_matches,us_relabel_matches]
QED

(* Extensional composition includes the new obligations from the first
   stop, translated along the second chart, before the final obligations. *)
Theorem us_regraft_compose:
  us_rows_hold f (us_regraft d (us_regraft c old middle) last) <=>
  us_rows_hold f (us_regraft (d o c) old (us_regraft d middle last))
Proof
  REWRITE_TAC[us_regraft_exact] >>
  `(f o d) o c = f o (d o c)` by simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem us_regraft_consistent:
  (!r. MEM r added ==> us_consistent r) /\ MEM row (us_regraft chart archived added)
  ==> us_consistent row
Proof
  simp[us_regraft_def,us_mem_product] >> metis_tac[us_merge_consistent]
QED

Definition us_no_collision_def:
  us_no_collision chart row <=>
    !x a y b. MEM (x,a) row /\ MEM (y,b) row /\ chart x = chart y ==> a = b
End

Theorem us_observation_descent:
  us_no_collision chart row <=> ?f. us_matches (f o chart) row
Proof
  simp[us_no_collision_def,us_matches_def,EVERY_MEM,FORALL_PROD] >>
  eq_tac >> strip_tac
  >- (qexists_tac `λz. @a. ?x. MEM (x,a) row /\ chart x = z` >>
      simp[] >> rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  metis_tac[]
QED

Theorem us_regraft_fixed:
  us_rows_hold f (us_regraft chart [row] (us_candidates fresh)) <=>
    us_matches (f o chart) row /\ us_holds f fresh
Proof simp[us_regraft_exact,us_rows_hold_def,us_candidates_exact]
QED

Theorem us_regraft_all:
  us_rows_hold f (us_regraft chart (us_candidates old) (us_candidates fresh)) <=>
    us_holds (f o chart) old /\ us_holds f fresh
Proof simp[us_regraft_exact,us_rows_hold_def,us_candidates_exact]
QED

Theorem us_rows_feasible:
  (!r. MEM r rows ==> us_consistent r) ==>
  (rows <> [] <=> ?f. us_rows_hold f rows)
Proof
  Cases_on `rows` >> simp[us_rows_hold_def] >> metis_tac[us_policy_extends]
QED

Theorem us_free_extension:
  us_regraft chart [row] [[]] <> [] <=> us_no_collision chart row
Proof
  `!r. MEM r (us_regraft chart [row] [[]]) ==> us_consistent r` by
    (rpt strip_tac >> irule us_regraft_consistent >>
     map_every qexists_tac [`[[]]`, `[row]`, `chart`] >> simp[us_consistent_def]) >>
  drule us_rows_feasible >> simp[us_observation_descent,us_regraft_exact,us_rows_hold_def,us_matches_def]
QED

(* Distinguish an old memory that cannot be represented after coarsening
   from a viable old memory whose decisions conflict with the new region. *)
Definition us_cross_agrees_def:
  us_cross_agrees chart old fresh <=>
    !k a b. MEM (k,a) old /\ MEM (chart k,b) fresh ==> a = b
End

Theorem us_joint_assignment:
  (?f. us_matches (f o chart) old /\ us_matches f fresh) <=>
  us_no_collision chart old /\ us_no_collision I fresh /\ us_cross_agrees chart old fresh
Proof
  simp[us_no_collision_def,us_cross_agrees_def,us_matches_def,EVERY_MEM,FORALL_PROD] >>
  eq_tac >> strip_tac >- metis_tac[] >>
  qexists_tac `λz. @a. MEM (z,a) fresh \/ ?x. MEM (x,a) old /\ chart x = z` >>
  simp[] >> conj_tac >> rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]
QED

Theorem us_repair_boundary:
  us_regraft chart [old] (us_candidates t) <> [] <=>
    us_no_collision chart old /\
    ?fresh. MEM fresh (us_candidates t) /\ us_cross_agrees chart old fresh
Proof
  `!r. MEM r (us_regraft chart [old] (us_candidates t)) ==> us_consistent r` by
   (rpt strip_tac >> irule us_regraft_consistent >>
    map_every qexists_tac [`us_candidates t`,`[old]`,`chart`] >>
    metis_tac[us_candidates_consistent]) >>
  `!fresh. MEM fresh (us_candidates t) ==> us_no_collision I fresh` by
    (simp[us_observation_descent] >> metis_tac[us_policy_extends,us_candidates_consistent]) >>
  drule us_rows_feasible >> simp[us_regraft_fixed,us_candidates_exact] >>
  metis_tac[us_joint_assignment]
QED
