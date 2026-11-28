Theory strategyAdmission
Ancestors
  strategySearch uniformStrategy alist list option arithmetic pair

(* A portable table can be checked against a different scenario in one walk.
   Guards read only decisions actually present in the table. *)
Definition sa_covers_def:
  sa_covers row (USStop b) = b /\
  sa_covers row (USGuard k a t) =
    (ALOOKUP row k = SOME a /\ sa_covers row t) /\
  sa_covers row (USAny t u) = (sa_covers row t \/ sa_covers row u) /\
  sa_covers row (USAll t u) = (sa_covers row t /\ sa_covers row u)
End

Definition sa_max_def:
  sa_max (USStop b) = 0n /\
  sa_max (USGuard k a t) = MAX a (sa_max t) /\
  sa_max (USAny t u) = MAX (sa_max t) (sa_max u) /\
  sa_max (USAll t u) = MAX (sa_max t) (sa_max u)
End

(* Actions are naturals, and an arena mentions finitely many positive guard
   atoms. One common fresh action makes every unspecified guard false. *)
Definition sa_complete_def:
  sa_complete row d k = case ALOOKUP row k of NONE => d | SOME a => a
End

Definition sa_default_def:
  sa_default t = SUC (sa_max t)
End

Definition sa_admit_def:
  sa_admit row t = if sa_covers row t then [1n] else [0;sa_default t]
End

Theorem sa_complete_extends:
  us_consistent row ==> us_matches (sa_complete row d) row
Proof
  simp[us_consistent_def,us_matches_def,EVERY_MEM,FORALL_PROD,sa_complete_def] >>
  rpt strip_tac >> imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Theorem sa_complete_exact:
  !t d. sa_max t < d ==> (us_holds (sa_complete row d) t <=> sa_covers row t)
Proof
  Induct >> simp[sa_max_def,sa_covers_def,us_holds_def,arithmeticTheory.MAX_LT] >>
  rpt gen_tac >> strip_tac >> Cases_on `ALOOKUP row n0` >> simp[sa_complete_def] >>
  metis_tac[prim_recTheory.LESS_REFL]
QED

Triviality sa_pinned:
  us_matches f row /\ ALOOKUP row k = SOME a ==> f k = a
Proof
  simp[us_matches_def,EVERY_MEM,FORALL_PROD] >> metis_tac[ALOOKUP_MEM]
QED

Theorem sa_covers_sound:
  !t. sa_covers row t /\ us_matches f row ==> us_holds f t
Proof
  Induct >> simp[us_holds_def,sa_covers_def] >>
  metis_tac[sa_pinned]
QED

Theorem sa_counterexample:
  us_consistent row /\ ~sa_covers row t ==>
    us_matches (sa_complete row (sa_default t)) row /\
    ~us_holds (sa_complete row (sa_default t)) t
Proof
  strip_tac >> simp[sa_default_def,sa_complete_extends,sa_complete_exact]
QED

Theorem sa_covers_exact:
  us_consistent row ==>
    (sa_covers row t <=> !f. us_matches f row ==> us_holds f t)
Proof metis_tac[sa_covers_sound,sa_counterexample]
QED

Theorem sa_solver_certificate:
  ss_solve t = SOME q ==> sa_covers q t
Proof metis_tac[ss_solve_guarantee,sa_covers_exact]
QED

Theorem sa_extension_certificate:
  us_consistent row /\ ss_extend row t = SOME q ==> sa_covers q t
Proof metis_tac[ss_extend_guarantee,sa_covers_exact]
QED

Theorem sa_admit_observation:
  us_consistent row ==>
  ((sa_admit row t = [1] <=> !f. us_matches f row ==> us_holds f t) /\
   (!d. sa_admit row t = [0;d] ==>
        d = sa_default t /\ us_matches (sa_complete row d) row /\
        ~us_holds (sa_complete row d) t))
Proof
  strip_tac >> Cases_on `sa_covers row t` >> simp[sa_admit_def] >>
  metis_tac[sa_covers_exact,sa_counterexample]
QED
