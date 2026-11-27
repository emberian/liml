Theory portView
Ancestors
  liveVat option

(* A change of presentation of the two-port board also changes the meaning
   of a selected position. Values stored at each port may carry evidence. *)
Definition rename_board_def:
  rename_board board p = board (flip_side p)
End

Definition fill_port_def:
  fill_port p board q = if q = p then NONE else board q
End

Theorem flip_back[simp]:
  !p. flip_side (flip_side p) = p
Proof
  Cases >> simp[flip_side_def]
QED

Theorem fill_commutes_with_rename:
  !p board. rename_board (fill_port p board) =
            fill_port (flip_side p) (rename_board board)
Proof
  Cases >> rw[FUN_EQ_THM] >> Cases_on `x` >>
    simp[rename_board_def, fill_port_def, flip_side_def]
QED

(* Growing specifically over left changes the observable symmetry. Two new
   addresses restrict to old left, while precisely one restricts to right.
   No injective renaming of the grown board can implement the old swap. *)
Theorem only_old_right_restricts_to_right:
  !p. (pull Grow p = Old Rhs) <=> p = Old Rhs
Proof
  Cases >> simp[pull_def]
QED

Theorem marked_growth_breaks_old_swap:
  ~(?f. (!x y. f x = f y ==> x = y) /\
        (!p. pull Grow (f p) = opposite (pull Grow p)))
Proof
  strip_tac >>
  `pull Grow (f Arrival) = Old Rhs /\
   pull Grow (f (Old Lhs)) = Old Rhs`
    by metis_tac[pull_def, opposite_def, flip_side_def] >>
  `f Arrival = Old Rhs /\ f (Old Lhs) = Old Rhs`
    by metis_tac[only_old_right_restricts_to_right] >>
  metis_tac[addr_distinct]
QED

(* An observer on the old board can query either side. Restricting a grown
   predicate Q to the two surviving addresses gives its only possible
   decoder, p |-> Q (Old p). The remaining obligation is the new arrival. *)
Theorem grow_predicate_decoder:
  !Q:addr -> bool.
    (!a p. pull Grow a = Old p ==> (Q a = Q (Old p))) <=>
    (Q Arrival = Q (Old Lhs))
Proof
  gen_tac >> eq_tac
  >- (strip_tac >> metis_tac[pull_def])
  >> strip_tac >> Cases >> simp[pull_def] >> metis_tac[]
QED

Theorem grow_predicate_descends_iff:
  !Q:addr -> bool.
    (?P:side -> bool. !a p. pull Grow a = Old p ==> (Q a = P p)) <=>
    (Q Arrival = Q (Old Lhs))
Proof
  gen_tac >> eq_tac
  >- (strip_tac >> metis_tac[pull_def])
  >> strip_tac >> qexists_tac `\p. Q (Old p)` >>
     simp[] >> metis_tac[grow_predicate_decoder]
QED

Theorem arrival_predicate_does_not_descend:
  ~(?P:side -> bool. !a p. pull Grow a = Old p ==> ((a = Arrival) = P p))
Proof
  mp_tac (Q.SPEC `\a. a = Arrival` grow_predicate_descends_iff) >> simp[]
QED
