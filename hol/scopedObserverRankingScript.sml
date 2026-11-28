Theory scopedObserverRanking
Ancestors sorting relation list arithmetic

Datatype:
  sor_candidate = <| sor_priority : num; sor_index : num; sor_site : num;
                     sor_ground : (num # num # num) |>
End

(* The ordinal is the original position in the offer, before eligibility
   filtering. It resolves priority ties independently of site number. *)
Definition sor_le_def:
  sor_le x y <=> x.sor_priority < y.sor_priority \/
    (x.sor_priority = y.sor_priority /\ x.sor_index <= y.sor_index)
End

Theorem sor_total:
  total sor_le
Proof rw[total_def,sor_le_def] >> decide_tac
QED

Theorem sor_transitive:
  transitive sor_le
Proof rw[transitive_def,sor_le_def] >> decide_tac
QED

Theorem sor_reflexive[simp]:
  sor_le x x
Proof simp[sor_le_def]
QED

Definition sor_first_def:
  sor_first seen [] = [] /\
  sor_first seen (x::xs) =
    if MEM x.sor_ground seen then sor_first seen xs
    else x :: sor_first (x.sor_ground::seen) xs
End

Definition sor_rank_def:
  sor_rank xs = sor_first [] (QSORT3 sor_le xs)
End

Triviality sor_first_member:
  !xs seen x. MEM x (sor_first seen xs) ==> MEM x xs /\ ~MEM x.sor_ground seen
Proof
  Induct >> simp[sor_first_def] >> rw[sor_first_def] >> gvs[] >> metis_tac[MEM]
QED

Triviality sor_first_coverage:
  !xs seen g. MEM g (MAP (λc. c.sor_ground) (sor_first seen xs)) <=>
    ~MEM g seen /\ MEM g (MAP (λc. c.sor_ground) xs)
Proof Induct >> simp[sor_first_def] >> rw[sor_first_def] >> gvs[] >> metis_tac[]
QED

Triviality sor_first_distinct:
  !xs seen. ALL_DISTINCT (MAP (λc. c.sor_ground) (sor_first seen xs))
Proof Induct >> simp[sor_first_def] >> rw[sor_first_def] >> simp[sor_first_coverage]
QED

Triviality sor_sorted:
  SORTED sor_le (x::xs) <=> SORTED sor_le xs /\ !y. MEM y xs ==> sor_le x y
Proof metis_tac[SORTED_EQ,sor_transitive]
QED

Triviality sor_first_sorted:
  !xs seen. SORTED sor_le xs ==> SORTED sor_le (sor_first seen xs)
Proof Induct >> simp[sor_first_def,sor_sorted] >> rw[] >> simp[sor_sorted] >> metis_tac[sor_first_member]
QED

Triviality sor_first_optimal:
  !xs seen x y. SORTED sor_le xs /\ MEM x (sor_first seen xs) /\ MEM y xs /\
                x.sor_ground = y.sor_ground ==> sor_le x y
Proof
  Induct >> simp[sor_first_def,sor_sorted] >> rw[] >> gvs[] >>
  metis_tac[sor_first_member,MEM,sor_reflexive]
QED

Theorem sor_rank_member:
  MEM x (sor_rank xs) ==> MEM x xs
Proof simp[sor_rank_def] >> metis_tac[sor_first_member,QSORT3_MEM]
QED

Theorem sor_rank_coverage:
  MEM g (MAP (λc. c.sor_ground) (sor_rank xs)) <=> MEM g (MAP (λc. c.sor_ground) xs)
Proof simp[sor_rank_def,sor_first_coverage] >> simp[MEM_MAP,QSORT3_MEM]
QED

Theorem sor_rank_distinct:
  ALL_DISTINCT (MAP (λc. c.sor_ground) (sor_rank xs))
Proof simp[sor_rank_def,sor_first_distinct]
QED

Theorem sor_rank_sorted:
  SORTED sor_le (sor_rank xs)
Proof simp[sor_rank_def,sor_first_sorted,QSORT3_SORTED,sor_transitive,sor_total]
QED

(* Every chosen representative minimizes the pair (priority, ordinal)
   across all eligible sites for exactly this ground. *)
Theorem sor_rank_optimal:
  MEM x (sor_rank xs) /\ MEM y xs /\ x.sor_ground = y.sor_ground ==> sor_le x y
Proof
  simp[sor_rank_def] >>
  metis_tac[sor_first_optimal,QSORT3_MEM,QSORT3_SORTED,sor_transitive,sor_total]
QED

Theorem sor_rank_priority:
  MEM x (sor_rank xs) /\ MEM y xs /\ x.sor_ground = y.sor_ground ==>
    x.sor_priority <= y.sor_priority /\
    (x.sor_priority = y.sor_priority ==> x.sor_index <= y.sor_index)
Proof strip_tac >> drule_all sor_rank_optimal >> rw[sor_le_def] >> decide_tac
QED

(* Dropped aliases of later ground representatives cannot outrank the head. *)
Theorem sor_rank_head_minimum:
  sor_rank xs = x::rest ==> MEM x xs /\ !y. MEM y xs ==> sor_le x y
Proof
  strip_tac >> conj_tac >- metis_tac[sor_rank_member,MEM] >>
  rpt strip_tac >>
  `MEM y.sor_ground (MAP (λc. c.sor_ground) xs)` by (simp[MEM_MAP] >> metis_tac[]) >>
  `?z. MEM z (sor_rank xs) /\ z.sor_ground = y.sor_ground` by
    metis_tac[sor_rank_coverage,MEM_MAP] >>
  `sor_le z y` by metis_tac[sor_rank_optimal] >>
  `SORTED sor_le (x::rest)` by metis_tac[sor_rank_sorted] >>
  metis_tac[sor_sorted,MEM,sor_reflexive,sor_transitive,transitive_def]
QED

(* Actual offers assign an index before filtering. Under that invariant the
   minimum characterizes precisely which original candidate will be kept. *)
Triviality sor_index_unique:
  !xs a b. ALL_DISTINCT (MAP (λc. c.sor_index) xs) /\ MEM a xs /\ MEM b xs /\
           a.sor_index = b.sor_index ==> a = b
Proof
  Induct >> simp[MEM_MAP] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem sor_rank_exact:
  ALL_DISTINCT (MAP (λc. c.sor_index) xs) ==>
  (MEM x (sor_rank xs) <=> MEM x xs /\
   !y. MEM y xs /\ y.sor_ground = x.sor_ground ==> sor_le x y)
Proof
  strip_tac >> eq_tac >- metis_tac[sor_rank_member,sor_rank_optimal] >>
  strip_tac >>
  `MEM x.sor_ground (MAP (λc. c.sor_ground) (sor_rank xs))` by
    (simp[sor_rank_coverage,MEM_MAP] >> metis_tac[]) >>
  fs[MEM_MAP] >> rename1 `x.sor_ground = z.sor_ground` >>
  `MEM z xs` by metis_tac[sor_rank_member] >>
  `sor_le x z /\ sor_le z x` by metis_tac[sor_rank_optimal] >>
  `x.sor_index = z.sor_index` by (fs[sor_le_def] >> decide_tac) >>
  metis_tac[sor_index_unique]
QED
