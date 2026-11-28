Theory replyProtocol
Ancestors
  requestTransport presentationAdmission residentConvertedReduction residentConvertedTyping
  residentCalculus residentReduction residentChecker list pair option pred_set

(* A finite reply protocol. The next field and the choice of continuation can
   mention every earlier field, the request and the observed clock. *)
Datatype:
  rp_code = RPReturn rc_ty rc_term
          | RPRead rc_ty rp_code
          | RPIf rc_term rc_term rp_code rp_code
End

Datatype:
  rp_head = RPValue rc_ty num | RPField rc_ty rp_code
End

Definition rp_formed_def:
  rp_formed J G (RPReturn A t) =
    (cv_wft J G A /\ cv_accept J G t A) /\
  rp_formed J G (RPRead A p) = (cv_wft J G A /\ rp_formed J (A::G) p) /\
  rp_formed J G (RPIf a b p q) =
    (cv_accept J G a RNat /\ cv_accept J G b RNat /\
     rp_formed J G p /\ rp_formed J G q)
End

(* Evaluating the branch produces an ordered manifest only for the chosen
   path. Type formation and the chosen field value have separate premises. *)
Definition rp_peek_def:
  rp_peek (RPReturn A t) vs = (RPValue A (rc_eval (rq_env vs) t),pa_tyfacts A ++ rc_facts t) /\
  rp_peek (RPRead A p) vs = (RPField A p,pa_tyfacts A) /\
  rp_peek (RPIf a b p q) vs =
    (let (h,ds) = if rc_eval (rq_env vs) a = rc_eval (rq_env vs) b
                  then rp_peek p vs else rp_peek q vs
     in (h,rc_facts a ++ rc_facts b ++ ds))
End

Definition rp_field_facts_def[simp]:
  rp_field_facts vs RNat (x:num) = [] /\
  rp_field_facts vs (RGround r k) x = [(rc_eval (rq_env vs) r,rc_eval (rq_env vs) k,x)]
End

Definition rp_step_def:
  rp_step (p,vs) x =
    case rp_peek p vs of
      (RPValue A v,ds) => NONE
    | (RPField A q,ds) => SOME ((q,x::vs),ds ++ rp_field_facts vs A x)
End

(* The cut-independent derivative stores the residual source with precisely
   the lexical environment it needs. It never grants evidence. *)
Definition rp_walk_def:
  rp_walk st [] = SOME (st,[]) /\
  rp_walk st (x::xs) =
    case rp_step st x of NONE => NONE | SOME (mid,ds) =>
      case rp_walk mid xs of NONE => NONE | SOME (last,es) => SOME (last,ds ++ es)
End

(* Direct receiving semantics, independently inspecting type and term support
   at the live cut. Each field must inhabit its type at the preceding values. *)
Definition rp_live_def:
  rp_live J (RPReturn A t) vs =
    (if cv_supported_type J A /\ rc_supported J t
     then SOME (RPValue A (rc_eval (rq_env vs) t)) else NONE) /\
  rp_live J (RPRead A p) vs =
    (if cv_supported_type J A then SOME (RPField A p) else NONE) /\
  rp_live J (RPIf a b p q) vs =
    (if rc_supported J a /\ rc_supported J b then
        if rc_eval (rq_env vs) a = rc_eval (rq_env vs) b
        then rp_live J p vs else rp_live J q vs
     else NONE)
End

Definition rp_take_def:
  rp_take J (p,vs) x =
    case rp_live J p vs of
      SOME (RPField A q) => if rc_sem_type J (rq_env vs) A x then SOME (q,x::vs) else NONE
    | _ => NONE
End

Definition rp_receive_def:
  rp_receive J st [] = SOME st /\
  rp_receive J st (x::xs) =
    case rp_take J st x of NONE => NONE | SOME mid => rp_receive J mid xs
End

Triviality rp_type_support:
  cv_supported_type (rc_admits fs) A <=> set (pa_tyfacts A) SUBSET set fs
Proof Cases_on `A` >> simp[pa_supported_list]
QED

Theorem rp_peek_live:
  !p vs. rp_live (rc_admits fs) p vs =
    if set (SND (rp_peek p vs)) SUBSET set fs then SOME (FST (rp_peek p vs)) else NONE
Proof
  Induct >> simp[rp_live_def,rp_peek_def,pa_supported_list,rp_type_support] >>
  rpt gen_tac >> rw[] >> pairarg_tac >> gvs[]
QED

Theorem rp_field_exact:
  rc_sem_type (rc_admits fs) (rq_env vs) A x <=>
  set (rp_field_facts vs A x) SUBSET set fs
Proof Cases_on `A` >> simp[rc_admits_def]
QED

Theorem rp_step_live:
  rp_take (rc_admits fs) st x =
    case rp_step st x of NONE => NONE | SOME (mid,ds) =>
      if set ds SUBSET set fs then SOME mid else NONE
Proof
  PairCases_on `st` >> simp[rp_take_def,rp_step_def,rp_peek_live] >>
  Cases_on `rp_peek st0 st1` >> Cases_on `q` >> simp[rp_field_exact] >> rw[] >> fs[] >> metis_tac[]
QED

Theorem rp_walk_append:
  !xs st ys. rp_walk st (xs ++ ys) =
    case rp_walk st xs of NONE => NONE | SOME (mid,ds) =>
      case rp_walk mid ys of NONE => NONE | SOME (last,es) => SOME (last,ds ++ es)
Proof
  Induct >> simp[rp_walk_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rp_receive_exact:
  !xs st. rp_receive (rc_admits fs) st xs =
    case rp_walk st xs of NONE => NONE | SOME (last,ds) =>
      if set ds SUBSET set fs then SOME last else NONE
Proof
  Induct >> simp[rp_walk_def,rp_receive_def,rp_step_live] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* A cached prefix can be reopened under a different vat's facts. Even a
   previously admitted prefix must be rechecked before using the suffix. *)
Theorem rp_resume_at_cut:
  rp_walk st prefix = SOME (mid,ds) ==>
  rp_receive (rc_admits fs) st (prefix ++ rest) =
    if set ds SUBSET set fs then rp_receive (rc_admits fs) mid rest else NONE
Proof
  strip_tac >> simp[rp_receive_exact,rp_walk_append] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rp_live_value_formed:
  !p G vs J A v. rp_formed J G p /\ rc_sem_env J G (rq_env vs) /\
    rp_live J p vs = SOME (RPValue A v) ==> rc_sem_type J (rq_env vs) A v
Proof
  Induct >> simp[rp_formed_def,rp_live_def,AllCaseEqs()] >>
  metis_tac[cv_accept_sound]
QED

Theorem rp_live_field_formed:
  !p G vs J A q. rp_formed J G p /\ rp_live J p vs = SOME (RPField A q) ==>
    cv_wft J G A /\ rp_formed J (A::G) q
Proof
  Induct >> simp[rp_formed_def,rp_live_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem rp_take_preserves:
  rp_formed J G p /\ rc_sem_env J G (rq_env vs) /\ rp_take J (p,vs) x = SOME (q,ws) ==>
  ?A. ws = x::vs /\ rp_formed J (A::G) q /\ rc_sem_env J (A::G) (rq_env ws)
Proof
  Cases_on `rp_live J p vs` >> simp[rp_take_def] >>
  Cases_on `x'` >> simp[] >> strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `rc_sem_type J (rq_env vs) A x` >>
  qexists_tac `A` >> simp[rq_env_def] >> metis_tac[rp_live_field_formed]
QED

Theorem rp_receive_preserves:
  !xs p vs G q ws. rp_formed J G p /\ rc_sem_env J G (rq_env vs) /\
    rp_receive J (p,vs) xs = SOME (q,ws) ==>
    ?D. rp_formed J (D ++ G) q /\ rc_sem_env J (D ++ G) (rq_env ws) /\
        LENGTH D = LENGTH xs /\ ws = REVERSE xs ++ vs
Proof
  Induct >- (simp[rp_receive_def] >> metis_tac[APPEND,LENGTH]) >>
  rpt gen_tac >> simp[rp_receive_def,AllCaseEqs()] >> strip_tac >>
  PairCases_on `mid` >> drule_all rp_take_preserves >> strip_tac >> gvs[] >>
  qpat_x_assum `!p vs G q ws. _` (qspecl_then [`mid0`,`h::vs`,`A::G`,`q`,`ws`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `D ++ [A]` >>
  `(D ++ [A]) ++ G = D ++ (A::G)` by (once_rewrite_tac[GSYM APPEND_ASSOC] >> simp[]) >>
  asm_rewrite_tac[] >> simp[] >> metis_tac[]
QED
