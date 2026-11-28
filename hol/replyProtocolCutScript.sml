Theory replyProtocolCut
Ancestors
  replyProtocol dependentFrameDemand dependentFrameRunLaws requestTransport
  residentConvertedReduction residentConvertedTyping residentCalculus residentChecker
  residentReduction list option pred_set pair

(* Source formation is decidable before a vat has evidence for every arm.
   At run time the active route is retyped at the particular cut. *)
Definition rp_checks_def:
  rp_checks J G t A =
    case cv_infer J G t of NONE => F | SOME B => cv_type_equal B A
End

Definition rp_check_code_def:
  rp_check_code G (RPReturn A t) =
    (cv_wft (K (K (K T))) G A /\ rp_checks (K (K (K T))) G t A) /\
  rp_check_code G (RPRead A p) =
    (cv_wft (K (K (K T))) G A /\ rp_check_code (A::G) p) /\
  rp_check_code G (RPIf a b p q) =
    (rp_checks (K (K (K T))) G a RNat /\ rp_checks (K (K (K T))) G b RNat /\
     rp_check_code G p /\ rp_check_code G q)
End

Theorem rp_checks_exact:
  rp_checks J G t A <=> cv_accept J G t A
Proof
  simp[rp_checks_def,cv_accept_def,cv_infer_exact] >>
  Cases_on `cv_infer J G t` >> simp[GSYM cv_infer_exact]
QED

Theorem rp_check_code_exact:
  !p G. rp_check_code G p <=> rp_formed (K (K (K T))) G p
Proof Induct >> simp[rp_check_code_def,rp_formed_def,rp_checks_exact]
QED

Theorem rp_field_shape:
  !p G vs J A q. rp_check_code G p /\ rp_live J p vs = SOME (RPField A q) ==>
      rp_check_code (A::G) q
Proof
  Induct >> simp[rp_check_code_def,rp_live_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem rp_cut_value:
  !p G vs J A v. rp_check_code G p /\ rc_sem_env J G (rq_env vs) /\
     rp_live J p vs = SOME (RPValue A v) ==>
       cv_wft J G A /\ rc_sem_type J (rq_env vs) A v
Proof
  Induct >> simp[rp_check_code_def,rp_live_def,rp_checks_exact,AllCaseEqs()] >>
  metis_tac[cv_type_recheck,cv_accept_recheck,cv_accept_sound]
QED

Theorem rp_cut_take:
  rp_check_code G p /\ rc_sem_env J G (rq_env vs) /\ rp_take J (p,vs) x = SOME (q,ws) ==>
  ?A. ws = x::vs /\ rp_check_code (A::G) q /\ rc_sem_env J (A::G) (rq_env ws)
Proof
  Cases_on `rp_live J p vs` >> simp[rp_take_def] >>
  Cases_on `x'` >> simp[] >> strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `rc_sem_type J (rq_env vs) A x` >>
  qexists_tac `A` >> simp[rq_env_def] >> metis_tac[rp_field_shape]
QED

Theorem rp_cut_receive:
  !xs p vs G q ws. rp_check_code G p /\ rc_sem_env J G (rq_env vs) /\
    rp_receive J (p,vs) xs = SOME (q,ws) ==>
    ?D. rp_check_code (D ++ G) q /\ rc_sem_env J (D ++ G) (rq_env ws) /\
        LENGTH D = LENGTH xs /\ ws = REVERSE xs ++ vs
Proof
  Induct >- (simp[rp_receive_def] >> metis_tac[APPEND,LENGTH]) >>
  rpt gen_tac >> simp[rp_receive_def,AllCaseEqs()] >> strip_tac >>
  PairCases_on `mid` >> drule_all rp_cut_take >> strip_tac >> gvs[] >>
  qpat_x_assum `!p vs G q ws. _` (qspecl_then [`mid0`,`h::vs`,`A::G`,`q`,`ws`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `D ++ [A]` >>
  `(D ++ [A]) ++ G = D ++ (A::G)` by (once_rewrite_tac[GSYM APPEND_ASSOC] >> simp[]) >>
  asm_rewrite_tac[] >> simp[] >> metis_tac[]
QED

(* Open the current reply to a resident by extending the original callback
   environment with its actual typed result. The receiving state comes from
   the transported receipt, including its clock even on a closed port loop. *)
Theorem rp_return_environment:
  (mode = 1 \/ mode = 2) /\
  df_run 3 n tape mode i old fresh ds seams fs vs s pre post l r w a B =
     [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rc_sem_env (rc_admits fs) (B::rq_context l vs) (rq_env (v::a0::w0::c::src::vs))
Proof
  strip_tac >>
  mp_tac (SPEC_ALL (Q.INST [`ph` |-> `3n`,`k` |-> `n:num`,`key` |-> `k:num`,
    `start` |-> `s:bool`,`ss` |-> `seams:(num#num) list`] df_run_selected_typed)) >>
  simp[rq_env_def]
QED

(* Each cut either needs facts, awaits a field of a particular type, or
   returns a value of the resident's chosen type. A bad source or a prefix
   extending past a return is a structural refusal. *)
Datatype:
  rp_view = RPBad | RPGap ((num # num # num) list) | RPWait rc_ty | RPYield rc_ty num
End

Definition rp_view_def:
  rp_inspect G vs p xs fs =
    if rp_check_code G p then
      case rp_walk (p,vs) xs of NONE => RPBad | SOME ((q,ws),ds) =>
        let (h,es) = rp_peek q ws ; missing = df_missing fs (ds ++ es) in
          if NULL missing then case h of RPValue A v => RPYield A v | RPField A next => RPWait A
          else RPGap missing
    else RPBad
End

Theorem rp_gap_exact:
  rp_inspect G vs p xs fs = RPGap holes <=>
  rp_check_code G p /\ ?q ws ds. rp_walk (p,vs) xs = SOME ((q,ws),ds) /\
    holes = df_missing fs (ds ++ SND (rp_peek q ws)) /\ holes <> []
Proof
  Cases_on `rp_check_code G p` >> simp[rp_view_def] >>
  Cases_on `rp_walk (p,vs) xs` >> simp[] >> PairCases_on `x` >>
  Cases_on `rp_peek x0 x1` >> simp[] >>
  Cases_on `df_missing fs (x2 ++ r)` >> Cases_on `q` >> simp[] >> eq_tac >> rw[]
QED

Theorem rp_yield_exact:
  rp_inspect G vs p xs fs = RPYield A v <=>
  rp_check_code G p /\ ?q ws. rp_receive (rc_admits fs) (p,vs) xs = SOME (q,ws) /\
    rp_live (rc_admits fs) q ws = SOME (RPValue A v)
Proof
  Cases_on `rp_check_code G p` >> simp[rp_view_def,rp_receive_exact] >>
  Cases_on `rp_walk (p,vs) xs` >> simp[] >> PairCases_on `x` >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  Cases_on `set x2 SUBSET set fs` >> simp[rp_peek_live,df_missing_empty,NULL_EQ] >>
  Cases_on `set r SUBSET set fs` >> simp[]
QED

Theorem rp_wait_exact:
  rp_inspect G vs p xs fs = RPWait A <=>
  rp_check_code G p /\ ?q ws next. rp_receive (rc_admits fs) (p,vs) xs = SOME (q,ws) /\
    rp_live (rc_admits fs) q ws = SOME (RPField A next)
Proof
  Cases_on `rp_check_code G p` >> simp[rp_view_def,rp_receive_exact] >>
  Cases_on `rp_walk (p,vs) xs` >> simp[] >> PairCases_on `x` >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  Cases_on `set x2 SUBSET set fs` >> simp[rp_peek_live,df_missing_empty,NULL_EQ] >>
  Cases_on `set r SUBSET set fs` >> simp[]
QED

Theorem rp_yield_typed:
  rc_sem_env (rc_admits fs) G (rq_env vs) /\ rp_inspect G vs p xs fs = RPYield A v ==>
    rc_sem_type (rc_admits fs) (rq_env (REVERSE xs ++ vs)) A v
Proof
  simp[rp_yield_exact] >> rpt strip_tac >>
  drule_all rp_cut_receive >> strip_tac >> metis_tac[rp_cut_value]
QED
