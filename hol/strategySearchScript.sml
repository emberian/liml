Theory strategySearch
Ancestors
  uniformStrategy list option arithmetic

(* Weight counts pending constructors. Splitting a conjunction replaces its
   root with its two children, and each alternative omits the other child. *)
Definition ss_size_def:
  ss_size (USStop b) = 1n /\
  ss_size (USGuard k a t) = SUC (ss_size t) /\
  ss_size (USAny t u) = SUC (ss_size t + ss_size u) /\
  ss_size (USAll t u) = SUC (ss_size t + ss_size u)
End

(* A choice is attempted together with the entire surrounding obligation.
   Failure may depend on a later guard that also reads the same observation. *)
Definition ss_search_def:
  ss_search [] row = SOME row /\
  ss_search (USStop b::ts) row = (if b then ss_search ts row else NONE) /\
  ss_search (USGuard k a t::ts) row =
    (case us_put k a row of NONE => NONE | SOME q => ss_search (t::ts) q) /\
  ss_search (USAny t u::ts) row =
    (case ss_search (t::ts) row of NONE => ss_search (u::ts) row
     | SOME q => SOME q) /\
  ss_search (USAll t u::ts) row = ss_search (t::u::ts) row
Termination
  WF_REL_TAC `measure (λ(ts,row). SUM (MAP ss_size ts))` >>
  simp[ss_size_def]
End

Definition ss_solve_def:
  ss_solve t = ss_search [t] []
End

Definition ss_extend_def:
  ss_extend row t = ss_search [t] row
End

Theorem ss_put_exact:
  us_put k a row = SOME q ==>
  (us_matches f q <=> f k = a /\ us_matches f row)
Proof
  strip_tac >> mp_tac (Q.INST [`xs` |-> `row`, `k` |-> `k`, `a` |-> `a`, `f` |-> `f`] us_put_matches) >>
  simp[]
QED

Theorem ss_goals_sufficient:
  !ts row. us_consistent row ==>
    case ss_search ts row of
      NONE => ~?f. us_matches f row /\ EVERY (us_holds f) ts
    | SOME q => us_consistent q /\
        !f. us_matches f q ==> us_matches f row /\ EVERY (us_holds f) ts
Proof
  ho_match_mp_tac ss_search_ind >> rpt conj_tac >> rpt gen_tac
  >- simp[ss_search_def]
  >- (Cases_on `b` >> simp[ss_search_def,us_holds_def] >>
      Cases_on `ss_search ts row` >> simp[] >> metis_tac[])
  >- (Cases_on `us_put k a row` >> simp[ss_search_def,us_holds_def]
      >- metis_tac[us_put_matches,optionTheory.NOT_NONE_SOME]
      >> Cases_on `ss_search (t::ts) x` >> simp[] >>
         metis_tac[ss_put_exact,us_put_consistent])
  >- (Cases_on `ss_search (t::ts) row` >> simp[ss_search_def,us_holds_def] >>
      Cases_on `ss_search (u::ts) row` >> simp[] >> metis_tac[])
  >> simp[ss_search_def,us_holds_def] >>
     Cases_on `ss_search (t::u::ts) row` >> simp[] >> metis_tac[]
QED

Theorem ss_extend_guarantee:
  us_consistent row /\ ss_extend row t = SOME q ==>
    us_consistent q /\
    !f. us_matches f q ==> us_matches f row /\ us_holds f t
Proof
  strip_tac >> mp_tac (Q.SPECL [`[t]`,`row`] ss_goals_sufficient) >>
  gvs[ss_extend_def]
QED

Theorem ss_extend_exists:
  us_consistent row ==>
    (IS_SOME (ss_extend row t) <=> ?f. us_matches f row /\ us_holds f t)
Proof
  strip_tac >> mp_tac (Q.SPECL [`[t]`,`row`] ss_goals_sufficient) >>
  Cases_on `ss_search [t] row` >> simp[ss_extend_def] >>
  metis_tac[us_policy_extends]
QED

Theorem ss_solve_exists:
  IS_SOME (ss_solve t) <=> ?f. us_holds f t
Proof
  mp_tac (Q.INST [`row` |-> `[]`,`t` |-> `t`] ss_extend_exists) >>
  simp[ss_extend_def,ss_solve_def,us_consistent_def,us_matches_def]
QED

Theorem ss_solve_guarantee:
  ss_solve t = SOME row ==>
    us_consistent row /\ us_holds (us_policy row) t /\
    !f. us_matches f row ==> us_holds f t
Proof
  strip_tac >>
  `us_consistent [] /\ ss_extend [] t = SOME row` by gvs[us_consistent_def,ss_extend_def,ss_solve_def] >>
  drule ss_extend_guarantee >> simp[] >> metis_tac[us_policy_extends]
QED
