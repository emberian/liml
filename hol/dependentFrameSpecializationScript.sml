Theory dependentFrameSpecialization
Ancestors
  requestTicketMoveLaws requestTicketAction requestTransport requestTransportLaws requestTicketComposition
  residentCalculus residentConvertedTyping residentConvertedSubstitution
  residentConvertedRegularity residentConversion residentChecker list arithmetic combin

(* Quote the actual endpoint evidence in the old callback telescope. The
   one remaining variable is the full clock at which the body will run. *)
Definition df_clock_sub_def:
  df_clock_sub vs src k w a =
    rc_cons (RKnown (2+src) k a) (rc_cons (RKnown src k w)
      (rc_cons (RVar 0) (rc_cons (RLit src) (RLit o rq_env vs))))
End

Triviality df_tail:
  rc_cons x s o SUC = s
Proof simp[FUN_EQ_THM]
QED

Triviality df_cons_subok:
  cv_subok J D (A::G) (rc_cons t s) <=>
    cv_subok J D G s /\ cv_accept J D t (rc_tsub s A)
Proof
  simp[cv_subok_def,EQ_IMP_THM] >> conj_tac
  >- (strip_tac >> conj_tac
      >- (rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >>
          simp[rc_tsub_tren,df_tail])
      >> first_x_assum (qspec_then `0` mp_tac) >> simp[rc_tsub_tren,df_tail])
  >> strip_tac >> Cases >> simp[rc_tsub_tren,df_tail,AllCaseEqs()] >> rpt strip_tac >> gvs[rc_tsub_tren,df_tail]
QED

Triviality df_lex:
  !vs. cv_subok J D (MAP (K RNat) vs) (RLit o rq_env vs)
Proof
  Induct >- simp[cv_subok_def] >> gen_tac >>
  `RLit o rq_env (h::vs) = rc_cons (RLit h) (RLit o rq_env vs)` by
    (simp[FUN_EQ_THM,rq_env_def] >> Cases >> simp[]) >>
  simp[df_cons_subok,cv_accept_def,cv_synth_shape]
QED

Triviality df_eval_cons:
  rc_eval e o rc_cons t s = rc_cons (rc_eval e t) (rc_eval e o s)
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Triviality df_second:
  rc_cons a (rc_cons b (rc_cons c s)) 2 = c
Proof rewrite_tac[DECIDE “2 = SUC (SUC 0)”,rc_cons_def]
QED

Theorem df_clock_sub_valid:
  k = rc_eval (rq_env vs) key ==>
  (cv_subok (rc_admits facts) [RNat] (rq_context key vs) (df_clock_sub vs src k w a) <=>
   rq_supported facts src k w a)
Proof
  strip_tac >> gvs[rq_context_def,df_clock_sub_def,df_cons_subok,
       SIMP_RULE (srw_ss()) [o_DEF] df_lex,df_second,rq_supported_def,
       cv_accept_def,cv_synth_shape,cv_type_equal_def,cv_index_equal_exact,
       rc_eval_sub,rc_eval_ren,df_eval_cons,o_DEF] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Triviality df_clock_environment:
  rc_eval e o df_clock_sub vs src k w a = rq_env (a::w::e 0::src::vs)
Proof
  pure_rewrite_tac[df_clock_sub_def,df_eval_cons,rq_env_def] >> simp[o_DEF] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem df_clock_specializes:
  rc_eval e (rc_sub (df_clock_sub vs src k w a) body) =
    rq_open_callback vs src body w a (e 0) /\
  (rc_sem_type J e (rc_tsub (df_clock_sub vs src k w a) B) v <=>
   rc_sem_type J (rq_env (a::w::e 0::src::vs)) B v)
Proof simp[rc_eval_sub,rc_sem_type_sub,df_clock_environment,rq_open_callback_def]
QED

Triviality df_clock_sound:
  cv_decide fs [RNat] t A ==> !e. rc_sem_type (rc_admits fs) e A (rc_eval e t)
Proof
  simp[cv_decide_exact] >> strip_tac >> gen_tac >>
  irule cv_accept_sound >> qexists_tac `[RNat]` >> simp[]
QED

Theorem df_checked_clock_residual:
  rq_move fs vs start pre post l r w a body B =
     [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  let sub = df_clock_sub vs src k w0 a0 in
    cv_decide fs [RNat] (rc_sub sub body) (rc_tsub sub B) /\
    rc_eval (rq_env [c]) (rc_sub sub body) = v /\
    !e. rc_eval e (rc_sub sub body) =
          rq_callback_back post (rq_open_callback vs src body) w1 a1 (e 0) /\
        rc_sem_type (rc_admits fs) e (rc_tsub sub B) (rc_eval e (rc_sub sub body))
Proof
  simp[LET_THM] >> strip_tac >>
  imp_res_tac (iffLR rq_move_success) >>
  `cv_decide fs [RNat] (rc_sub (df_clock_sub vs src k w0 a0) body)
                       (rc_tsub (df_clock_sub vs src k w0 a0) B)` by
    (irule cv_decide_substitution >> conj_tac >- simp[cv_wfctx_def,cv_wft_def] >>
     qexists_tac `rq_context l vs` >> metis_tac[df_clock_sub_valid]) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- simp[df_clock_specializes,rq_open_callback_def,rq_env_def] >>
  gen_tac >> conj_tac
  >- simp[df_clock_specializes,rq_callback_back_def] >>
  metis_tac[df_clock_sound]
QED
