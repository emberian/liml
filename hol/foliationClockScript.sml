Theory foliationClock
Ancestors
  arithmetic list option pair relation

(* The vertices carry resident-computed natural clock readings. Edges are
   the immutable history's generating causes. A strict rise on each edge
   makes equal-level vertices incomparable under causal reachability. *)
Definition rank_of_def:
  rank_of (v:num) ([]:(num # num) list) = NONE /\
  rank_of v ((w,n)::rs) = if v = w then SOME n else rank_of v rs
End

Definition unique_clock_def:
  unique_clock ([]:(num # num) list) = T /\
  unique_clock ((v,n)::rs) = (rank_of v rs = NONE /\ unique_clock rs)
End

Definition edge_increases_def:
  edge_increases rs (u,v) =
    case rank_of u rs of NONE => F | SOME m =>
      case rank_of v rs of NONE => F | SOME n => m < n
End

Definition edges_increase_def:
  edges_increase rs [] = T /\
  edges_increase rs (e::es) = (edge_increases rs e /\ edges_increase rs es)
End

Definition valid_clock_def:
  valid_clock rs es = (unique_clock rs /\ edges_increase rs es)
End

Definition clock_cut_def:
  clock_cut (k:num) ([]:(num # num) list) = [] /\
  clock_cut k ((v,n)::rs) =
    if n <= k then v::clock_cut k rs else clock_cut k rs
End

Theorem rank_none_iff:
  !rs v. rank_of v rs = NONE <=> ~MEM v (MAP FST rs)
Proof
  Induct >> simp[rank_of_def,FORALL_PROD] >> rw[rank_of_def] >> metis_tac[]
QED

Theorem unique_clock_iff:
  !rs. unique_clock rs <=> ALL_DISTINCT (MAP FST rs)
Proof
  Induct >> simp[unique_clock_def,FORALL_PROD,rank_none_iff]
QED

Theorem rank_some_iff:
  !rs v n. unique_clock rs ==> (rank_of v rs = SOME n <=> MEM (v,n) rs)
Proof
  Induct >> simp[rank_of_def,unique_clock_def,FORALL_PROD] >>
  rw[rank_of_def,unique_clock_def] >> gvs[rank_none_iff,MEM_MAP] >> metis_tac[FST]
QED

Theorem cut_member:
  !rs k v. MEM v (clock_cut k rs) <=> ?n. MEM (v,n) rs /\ n <= k
Proof
  Induct >> simp[clock_cut_def,FORALL_PROD] >> rw[clock_cut_def] >> metis_tac[]
QED

Theorem valid_cut_member:
  valid_clock rs es ==>
  (MEM v (clock_cut k rs) <=> ?n. rank_of v rs = SOME n /\ n <= k)
Proof
  metis_tac[cut_member,rank_some_iff,valid_clock_def]
QED

Theorem edges_increase_iff:
  !es. edges_increase rs es <=> !e. MEM e es ==> edge_increases rs e
Proof
  Induct >> simp[edges_increase_def] >> metis_tac[]
QED

Theorem edge_increases_iff:
  edge_increases rs (u,v) <=>
  ?m n. rank_of u rs = SOME m /\ rank_of v rs = SOME n /\ m < n
Proof
  Cases_on `rank_of u rs` >> Cases_on `rank_of v rs` >> simp[edge_increases_def]
QED

Theorem valid_clock_exact:
  valid_clock rs es <=>
  ALL_DISTINCT (MAP FST rs) /\
  !u v. MEM (u,v) es ==>
    ?m n. rank_of u rs = SOME m /\ rank_of v rs = SOME n /\ m < n
Proof
  simp[valid_clock_def,unique_clock_iff,edges_increase_iff,FORALL_PROD,edge_increases_iff]
QED

Theorem causal_rank_increases:
  valid_clock rs es ==>
  !u v. TC (\x y. MEM (x,y) es) u v ==>
    ?m n. rank_of u rs = SOME m /\ rank_of v rs = SOME n /\ m < n
Proof
  strip_tac >> ho_match_mp_tac TC_INDUCT >> simp[] >> conj_tac
  >- metis_tac[valid_clock_exact]
  >> rpt strip_tac >> gvs[] >> metis_tac[LESS_TRANS,SOME_11]
QED

Theorem all_cuts_lower_closed:
  valid_clock rs es /\ TC (\x y. MEM (x,y) es) u v /\ MEM v (clock_cut k rs)
  ==> MEM u (clock_cut k rs)
Proof
  metis_tac[causal_rank_increases,valid_cut_member,SOME_11,LESS_IMP_LESS_OR_EQ,LESS_EQ_TRANS]
QED

Theorem valid_clock_acyclic:
  valid_clock rs es ==> !v. ~TC (\x y. MEM (x,y) es) v v
Proof
  metis_tac[causal_rank_increases,SOME_11,prim_recTheory.LESS_REFL]
QED

Theorem same_leaf_concurrent:
  valid_clock rs es /\ rank_of u rs = SOME n /\ rank_of v rs = SOME n ==>
  ~TC (\x y. MEM (x,y) es) u v /\ ~TC (\x y. MEM (x,y) es) v u
Proof
  metis_tac[causal_rank_increases,SOME_11,prim_recTheory.LESS_REFL]
QED

Theorem cuts_nested:
  k <= k' /\ MEM v (clock_cut k rs) ==> MEM v (clock_cut k' rs)
Proof
  metis_tac[cut_member,LESS_EQ_TRANS]
QED

Theorem cuts_cover_declared_events:
  (?k. MEM v (clock_cut k rs)) <=> MEM v (MAP FST rs)
Proof
  simp[cut_member,MEM_MAP,EXISTS_PROD] >> metis_tac[LESS_EQ_REFL]
QED

(* A shared cause may precede two independent branches. Observing at the
   same clock coordinate after changing the ranking can drop one branch
   and acquire the other, even though both clocks validate on that DAG. *)
Theorem alternate_clocks_incomparable_cuts:
  let es = [(0,1);(0,2)] in
  let a = [(0,0);(1,1);(2,2)] in
  let b = [(0,0);(1,2);(2,1)] in
    valid_clock a es /\ valid_clock b es /\
    clock_cut 1 a = [0;1] /\ clock_cut 1 b = [0;2]
Proof
  EVAL_TAC
QED

(* An author may use a different time calibration. A strictly increasing
   recoding preserves every causal comparison and each corresponding cut,
   with its entire ordered enumeration, hence any observation of that list. *)
Definition recalibrate_def:
  recalibrate (f:num->num) ([]:(num # num) list) = [] /\
  recalibrate f ((v,n)::rs) = (v,f n)::recalibrate f rs
End

Theorem calibration_ranks:
  !rs v. rank_of v (recalibrate f rs) = OPTION_MAP f (rank_of v rs)
Proof
  Induct >> simp[recalibrate_def,rank_of_def,FORALL_PROD] >> rw[rank_of_def]
QED

Theorem calibration_vertices:
  !rs. MAP FST (recalibrate f rs) = MAP FST rs
Proof
  Induct >> simp[recalibrate_def,FORALL_PROD]
QED

Theorem calibrated_clock_valid:
  (!m n. m < n ==> f m < f n) /\ valid_clock rs es ==>
  valid_clock (recalibrate f rs) es
Proof
  simp[valid_clock_exact,calibration_vertices,calibration_ranks] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

Theorem strict_calibration_order:
  (!m n:num. m < n ==> (f:num->num) m < f n) ==>
  !a b. (f a <= f b <=> a <= b)
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `a < b` >> Cases_on `b < a`
  >> fs[] >> metis_tac[LESS_CASES,LESS_LESS_CASES,LESS_EQ_REFL,NOT_LESS,LESS_IMP_LESS_OR_EQ]
QED

Theorem calibrated_cut_exact:
  (!m n. m < n ==> f m < f n) ==>
  !rs k. clock_cut (f k) (recalibrate f rs) = clock_cut k rs
Proof
  strip_tac >> Induct >> simp[clock_cut_def,recalibrate_def,FORALL_PROD] >>
  rw[clock_cut_def] >> metis_tac[strict_calibration_order]
QED

Theorem finite_clock_has_final_cut:
  !rs. ?k. !level. k <= level ==> clock_cut level rs = MAP FST rs
Proof
  Induct
  >- simp[clock_cut_def]
  >> Cases >> rw[] >> first_x_assum strip_assume_tac >>
     qexists_tac `MAX r k` >> rw[clock_cut_def] >> fs[MAX_DEF] >> decide_tac
QED

(* Complete the cut characterization. On a finite history with an admitted
   grading, a desired causally closed view is realizable by scheduling its
   complement after the old clock's bound. Both sides retain their internal
   order. Only the immutable edges constrain the requested reordering. *)
Definition delay_complement_def:
  delay_complement keep (bound:num) ([]:(num # num) list) = [] /\
  delay_complement keep bound ((v,n)::rs) =
    (v, if keep v then n else SUC bound + n) ::
    delay_complement keep bound rs
End

Theorem finite_ranks_bounded[local]:
  !rs:(num # num) list. ?bound. !v n. MEM (v,n) rs ==> n <= bound
Proof
  Induct >- simp[] >> Cases >> rw[] >> first_x_assum strip_assume_tac >>
  qexists_tac `MAX bound r` >> rw[] >> gvs[] >>
  first_x_assum drule >> simp[MAX_DEF] >> decide_tac
QED

Theorem delay_vertices:
  !rs. MAP FST (delay_complement keep b rs) = MAP FST rs
Proof
  Induct >> simp[delay_complement_def,FORALL_PROD]
QED

Theorem delay_rank:
  !rs v. rank_of v (delay_complement keep b rs) =
         OPTION_MAP (\n. if keep v then n else SUC b + n) (rank_of v rs)
Proof
  Induct >> simp[delay_complement_def,rank_of_def,FORALL_PROD] >> rw[rank_of_def]
QED

Theorem delaying_complement_valid:
  valid_clock rs es /\ (!v n. MEM (v,n) rs ==> n <= bound) /\
  (!p c. MEM (p,c) es /\ keep c ==> keep p) ==>
  valid_clock (delay_complement keep bound rs) es
Proof
  strip_tac >> simp[valid_clock_exact,delay_vertices,delay_rank] >>
  conj_tac >- metis_tac[valid_clock_exact] >>
  rpt gen_tac >> strip_tac >>
  `?a b. rank_of u rs = SOME a /\ rank_of v rs = SOME b /\ a < b`
    by metis_tac[valid_clock_exact] >>
  `a <= bound /\ b <= bound` by metis_tac[rank_some_iff,valid_clock_def] >>
  Cases_on `keep u` >> Cases_on `keep v` >> gvs[] >> res_tac >> decide_tac
QED

Theorem delayed_cut:
  !rs. (!v n. MEM (v,n) rs ==> n <= bound) ==>
  clock_cut bound (delay_complement keep bound rs) = FILTER keep (MAP FST rs)
Proof
  Induct >> simp[delay_complement_def,clock_cut_def,FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  `p_2 <= bound` by metis_tac[] >>
  `clock_cut bound (delay_complement keep bound rs) = FILTER keep (MAP FST rs)`
    by metis_tac[] >>
  Cases_on `keep p_1` >> simp[]
QED

Theorem lower_sets_are_exact_cuts:
  valid_clock rs es ==>
  ((?other level. MAP FST other = MAP FST rs /\ valid_clock other es /\
         clock_cut level other = FILTER keep (MAP FST rs)) <=>
   (!p c. MEM (p,c) es /\ keep c ==> keep p))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `?a b. rank_of p rs = SOME a /\ rank_of c rs = SOME b /\ a < b`
        by metis_tac[valid_clock_exact] >>
      `MEM c (MAP FST rs)` by metis_tac[rank_none_iff,NOT_SOME_NONE] >>
      `MEM c (clock_cut level other)` by simp[MEM_FILTER] >>
      `TC (\x y. MEM (x,y) es) p c` by (irule (CONJUNCT1 (Q.ISPEC `\x y. MEM (x,y) (es:(num # num) list)` TC_RULES)) >> simp[]) >>
      metis_tac[all_cuts_lower_closed,MEM_FILTER])
  >> strip_tac >>
  mp_tac (Q.SPEC `rs` finite_ranks_bounded) >> strip_tac >>
  map_every qexists_tac [`delay_complement keep bound rs`,`bound`] >>
  simp[delay_vertices] >> metis_tac[delaying_complement_valid,delayed_cut]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n) (DB.thms "foliationClock");
