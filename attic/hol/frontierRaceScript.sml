Theory frontierRace
Ancestors
  frontierSequentiality frontierContinuity frontierReplay arithmetic list option pair

(* At a fixed cut, schedule every lane with every finite interaction budget.
   A blocked lane gives up its slot. Lane i with a length-k witness has
   had a turn by the end of round i+k. This is a bounded replay scheduler:
   it uses the existing observer step and returns that observer's receipt. *)
Definition afr_diagonal_def:
  afr_diagonal 0 budget = [] /\
  afr_diagonal (SUC width) budget =
    (width,budget)::afr_diagonal width (SUC budget)
End

Definition afr_schedule_def:
  afr_schedule 0 = [] /\
  afr_schedule (SUC n) = afr_schedule n ++ afr_diagonal (SUC n) 0
End

Theorem afr_diagonal_exact:
  !width budget. MEM (i,k) (afr_diagonal width budget) <=>
    i < width /\ i + k + 1 = width + budget
Proof
  Induct >> simp[afr_diagonal_def] >> rpt strip_tac >> DECIDE_TAC
QED

Theorem afr_scheduled:
  !n. MEM (i,k) (afr_schedule n) <=> i + k < n
Proof
  Induct >> simp[afr_schedule_def,afr_diagonal_exact] >> DECIDE_TAC
QED

Definition afr_try_def:
  afr_try steps starts db i n =
    let (t,u) = af_walk (steps i) db n (starts i)
    in if steps i u = INL T then SOME (t,u) else NONE
End

Theorem afr_try_sound:
  afr_try steps starts db i n = SOME (t,u) ==>
    af_run (steps i) db (starts i) t u /\ steps i u = INL T
Proof
  Cases_on `af_walk (steps i) db n (starts i)` >>
  simp[afr_try_def] >> metis_tac[af_walk_sound]
QED

Theorem afr_try_witness:
  af_run (steps i) db (starts i) t u /\ steps i u = INL T ==>
   afr_try steps starts db i (LENGTH t) = SOME (t,u)
Proof
  simp[afr_try_def,af_walk_exact]
QED

Definition afr_first_def:
  afr_first probe [] = NONE /\
  afr_first probe ((i,k)::more) =
    case probe i k of NONE => afr_first probe more
                    | SOME evidence => SOME (i,evidence)
End

Theorem afr_first_some:
  !xs. IS_SOME (afr_first probe xs) <=>
    ?i k. MEM (i,k) xs /\ IS_SOME (probe i k)
Proof
  Induct >> simp[afr_first_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `probe h0 h1` >> simp[afr_first_def] >> metis_tac[IS_SOME_DEF]
QED

Theorem afr_first_source:
  !xs i r. afr_first probe xs = SOME (i,r) ==>
    ?k. MEM (i,k) xs /\ probe i k = SOME r
Proof
  Induct >> simp[afr_first_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `probe h0 h1` >> simp[afr_first_def] >> metis_tac[IS_SOME_DEF]
QED

Theorem afr_first_keep:
  !xs ys r. afr_first probe xs = SOME r ==>
    afr_first probe (xs ++ ys) = SOME r
Proof
  Induct >> simp[afr_first_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `probe h0 h1` >> simp[afr_first_def]
QED

Definition afr_race_def:
  afr_race steps starts db n =
    afr_first (afr_try steps starts db) (afr_schedule n)
End

Theorem afr_receipt:
  afr_race steps starts db n = SOME (i,t,u) ==>
   af_run (steps i) db (starts i) t u /\ steps i u = INL T
Proof
  simp[afr_race_def] >> metis_tac[afr_first_source,afr_try_sound]
QED

Theorem afr_keep:
  afr_race steps starts db n = SOME r ==>
    afr_race steps starts db (SUC n) = SOME r
Proof
  simp[afr_race_def,afr_schedule_def,afr_first_keep]
QED

Theorem afr_by_round:
  af_run (steps i) db (starts i) t u /\ steps i u = INL T /\ i + LENGTH t < n ==>
    IS_SOME (afr_race steps starts db n)
Proof
  rw[afr_race_def,afr_first_some,afr_scheduled] >>
  qexistsl_tac [`i`,`LENGTH t`] >> simp[] >> metis_tac[afr_try_witness,IS_SOME_DEF]
QED

Theorem afr_eventually:
  (?n. IS_SOME (afr_race steps starts db n)) <=>
    ?i. afq_accept (steps i) (starts i) db
Proof
  eq_tac >> strip_tac
  >- (Cases_on `afr_race steps starts db n` >> gvs[] >>
      PairCases_on `x` >> drule afr_receipt >> metis_tac[afq_accept_def]) >>
  fs[afq_accept_def] >> qexists_tac `SUC (i + LENGTH t)` >>
  `i + LENGTH t < SUC (i + LENGTH t)` by DECIDE_TAC >> metis_tac[afr_by_round]
QED

(* An enumeration can leave indices empty. Each populated index runs the
   same serial verifier on its own evidence tape. No procedure for finding
   an enumeration of an arbitrary open predicate is assumed. *)
Theorem afr_listed_certificates:
  (?n. IS_SOME (afr_race (λi. afq_checker) listing db n)) <=>
    ?i t. listing i = SOME t /\ af_valid db t
Proof
  simp[afr_eventually] >> eq_tac >> strip_tac
  >- (Cases_on `listing i` >> gvs[afq_check_tape] >>
      metis_tac[afq_accept_return,afq_checker_def]) >>
  qexists_tac `i` >> simp[afq_check_tape]
QED

(* Only two distinct certificate lanes are needed. Neither first question
   has to produce evidence before the other lane can finish. *)
Definition afr_probe_def:
  afr_probe (i:num) = [(i <> 0,())]
End

Theorem afr_parallel_or:
  afq_any d <=> ?i. afq_accept afq_checker (SOME (afr_probe i)) d
Proof
  simp[afq_any_def,afq_check_tape,af_valid_def,afr_probe_def] >>
  eq_tac >> strip_tac
  >- (Cases_on `q` >- (qexists_tac `1` >> fs[]) >>
      qexists_tac `0` >> fs[]) >>
  metis_tac[]
QED

Theorem afr_parallel_or_race:
  (?n. IS_SOME (afr_race (λi. afq_checker) (λi. SOME (afr_probe i)) d n)) <=> afq_any d
Proof
  simp[afr_eventually,afr_parallel_or]
QED
