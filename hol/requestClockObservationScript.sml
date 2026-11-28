Theory requestClockObservation
Ancestors
  residentCalculus residentConversion requestTransport requestTransportLaws
  requestTicketMoveLaws requestTicketAction requestTicketComposition residentChecker arithmetic list combin

(* Replacing one coordinate preserves the captured lexical environment. *)
Definition obs_set_def:
  obs_set k (c:num) (e:num -> num) i = if i = k then c else e i
End

(* Two evaluations suffice. In particular we need not expand a let that
   duplicates a large subexpression into a list of variable occurrences. *)
Definition obs_weight_def:
  obs_weight k t = rc_eval (cv_basis k) t - rc_eval cv_zero t
End

Theorem obs_sum_split[local]:
  !xs k e c. SUM (MAP (obs_set k c e) xs) =
      SUM (MAP (obs_set k 0 e) xs) + LENGTH (FILTER ($= k) xs) * c
Proof
  Induct >- simp[] >> rpt gen_tac >>
  first_x_assum (qspecl_then [`k`,`e`,`c`] mp_tac) >>
  Cases_on `h = k` >> simp[obs_set_def,MULT_CLAUSES] >> decide_tac
QED

Theorem obs_affine_slice[local]:
  rc_eval (obs_set k c e) t = rc_eval (obs_set k 0 e) t +
    LENGTH (FILTER ($= k) (SND (cv_affine t))) * c
Proof
  rewrite_tac[GSYM cv_affine_denotes,cv_value_def] >>
  mp_tac (Q.SPECL [`SND (cv_affine t)`,`k`,`e`,`c`] obs_sum_split) >> decide_tac
QED

Theorem obs_weight_multiplicity:
  obs_weight k t = LENGTH (FILTER ($= k) (SND (cv_affine t)))
Proof
  `obs_set k 1 cv_zero = cv_basis k` by
    (simp[FUN_EQ_THM,obs_set_def,cv_basis_def,cv_zero_def] >> metis_tac[]) >>
  `obs_set k 0 cv_zero = cv_zero` by simp[FUN_EQ_THM,obs_set_def,cv_zero_def] >>
  mp_tac (Q.INST [`c` |-> `1`, `e` |-> `cv_zero`] obs_affine_slice) >>
  simp[obs_weight_def]
QED

Theorem obs_response:
  rc_eval (obs_set k c e) t = rc_eval (obs_set k 0 e) t + obs_weight k t * c
Proof
  rewrite_tac[obs_weight_multiplicity] >> irule obs_affine_slice
QED

Theorem obs_outcome_exact:
  (rc_eval (obs_set k c e) t = rc_eval (obs_set k d e) t) <=>
    obs_weight k t = 0 \/ c = d
Proof
  once_rewrite_tac[obs_response] >> simp[]
QED

Theorem obs_all_clocks_exact:
  (!e c d. rc_eval (obs_set k c e) t = rc_eval (obs_set k d e) t) <=>
    obs_weight k t = 0
Proof
  simp[obs_outcome_exact] >> metis_tac[DECIDE ``0n <> 1``]
QED

(* Two different closures can compensate for different routes. Specialising
   only their clock slot gives a finite test on the remaining open context. *)
Definition obs_specialise_def:
  obs_specialise k c t = rc_sub (\i. if i = k then RLit c else RVar i) t
End

Theorem obs_specialise_eval:
  rc_eval e (obs_specialise k c t) = rc_eval (obs_set k c e) t
Proof
  simp[obs_specialise_def,rc_eval_sub] >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM,obs_set_def] >> rw[]
QED

Definition obs_route_equal_def:
  obs_route_equal p t q u <=>
    cv_index_equal (obs_specialise 2 (rq_clock_code p) t)
                   (obs_specialise 2 (rq_clock_code q) u)
End

Theorem obs_route_equal_exact:
  obs_route_equal p t q u <=>
    !e. rc_eval (obs_set 2 (rq_clock_code p) e) t =
        rc_eval (obs_set 2 (rq_clock_code q) e) u
Proof
  simp[obs_route_equal_def,cv_index_equal_exact,obs_specialise_eval]
QED

Theorem obs_route_equal_self:
  obs_route_equal p t q t <=> obs_weight 2 t = 0 \/ p = q
Proof
  simp[obs_route_equal_exact,obs_outcome_exact,rq_clock_faithful]
QED

Theorem obs_callback_env[local]:
  rq_env (a::w::c::src::vs) = obs_set 2 c (rq_env (a::w::0::src::vs))
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rq_env_def,obs_set_def] >>
  Cases_on `n` >> simp[] >> Cases_on `n'` >> simp[]
QED

Theorem obs_saved_callback_exact:
  (rq_open_callback vs src t w a (rq_clock_code p) =
   rq_open_callback vs src t w a (rq_clock_code q)) <=>
  obs_weight 2 t = 0 \/ p = q
Proof
  rewrite_tac[rq_open_callback_def] >> once_rewrite_tac[obs_callback_env] >>
  simp[obs_outcome_exact,rq_clock_faithful]
QED

(* Two actual successful transports with the same pulled-back reply have
   the same source callback environment apart from its clock. The fifth
   receipt word always separates unequal routes. The tenth has precisely
   the sensitivity computed by obs_weight, even for open closures. *)
Theorem obs_move_observations:
  rq_move fs vs start pre u l r w a t B =
    [1;k1;s1;d1;c1;x1;y1;z1;b1;v1] /\
  rq_move fs vs start pre v l r w a t B =
    [1;k2;s2;d2;c2;x2;y2;z2;b2;v2] /\
  rq_ticket_move u a = rq_ticket_move v a ==>
  ((c1 = c2) <=> u = v) /\
  ((v1 = v2) <=> obs_weight 2 t = 0 \/ u = v)
Proof
  simp[rq_move_success] >> strip_tac >> gvs[] >>
  simp[GSYM rq_open_callback_def,obs_saved_callback_exact,rq_clock_faithful]
QED

(* In a ground judgement the database observes three coordinates. Equality of
   the numeric answer can leave the statement root or key observably different.
   Quantifying over finite databases is exact: one singleton already separates
   a pair of distinct claims. *)
Theorem obs_database_ext[local]:
  (!fs:'a list. MEM x fs <=> MEM y fs) <=> x = y
Proof
  eq_tac >- (disch_then (qspec_then `[x]` mp_tac) >> simp[] >> metis_tac[]) >>
  simp[]
QED

Theorem obs_ground_statement_exact:
  let ep = obs_set 2 (rq_clock_code p) e;
      eq = obs_set 2 (rq_clock_code q) e
  in
    (!fs. rc_sem_type (rc_admits fs) ep (RGround root key) (rc_eval ep t) <=>
          rc_sem_type (rc_admits fs) eq (RGround root key) (rc_eval eq t)) <=>
    p = q \/ (obs_weight 2 root = 0 /\ obs_weight 2 key = 0 /\ obs_weight 2 t = 0)
Proof
  simp[LET_THM,rc_admits_def,obs_database_ext,obs_outcome_exact,rq_clock_faithful] >>
  metis_tac[]
QED

(* This decides whether two candidate branch implementations pose the same
   evidence query after their respective clocks are installed. *)
Theorem obs_ground_route_equal:
  (obs_route_equal p r q s /\ obs_route_equal p j q k /\ obs_route_equal p t q u) <=>
    !e fs. let ep = obs_set 2 (rq_clock_code p) e;
               eq = obs_set 2 (rq_clock_code q) e
           in rc_sem_type (rc_admits fs) ep (RGround r j) (rc_eval ep t) <=>
              rc_sem_type (rc_admits fs) eq (RGround s k) (rc_eval eq u)
Proof
  simp[LET_THM,rc_admits_def,obs_route_equal_exact,obs_database_ext] >> metis_tac[]
QED

Theorem obs_route_compensation:
  obs_route_equal [T;F] (RAdd (RVar 2) (RLit 1)) [F;T] (RVar 2) /\
  ~obs_route_equal [T;F] (RVar 2) [F;T] (RVar 2)
Proof EVAL_TAC
QED

Theorem rq_move_clock_let_examples:
  let fs = [(0,7,20);(2,7,30);(1,7,21);(3,7,31)];
      run = (\p b. rq_move fs [9] F [] p (RLit 7) (RLit 7) 20 31 b RNat);
      ignore_clock = RLet (RVar 2) (RVar 5);
      twice_clock = RLet (RVar 2) (RAdd (RVar 0) (RVar 0))
  in
    run [T;F] ignore_clock = [1;7;0;1;5;20;21;30;31;9] /\
    run [F;T] ignore_clock = [1;7;0;1;6;20;21;30;31;9] /\
    run [T;F] twice_clock  = [1;7;0;1;5;20;21;30;31;10] /\
    run [F;T] twice_clock  = [1;7;0;1;6;20;21;30;31;12]
Proof EVAL_TAC
QED
