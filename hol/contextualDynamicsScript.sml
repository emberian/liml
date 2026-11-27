Theory contextualDynamics
Ancestors
  residentCalculus residentDynamics numpair list option pair combin

(* A finite interaction language with dependent data at every effect site.
   The most recent successful computation binds variable 0 in CBind's body.
   RGround r q classifies historical evidence for this root and this query.
   Current effect authority is independent and may change between turns. *)
Datatype:
  cx_prog = CReturn rc_term | CAwait rc_term rc_term
          | CUse rc_term rc_term rc_term | CAlt cx_prog cx_prog
          | CBind cx_prog cx_prog
End

Inductive cx_has:
  (!G t A. rc_has J G t A ==> cx_has J G (CReturn t) A) /\
  (!G r q. rc_has J G r RNat /\ rc_has J G q RNat ==>
     cx_has J G (CAwait r q) (RGround r q)) /\
  (!G r q p. rc_has J G r RNat /\ rc_has J G q RNat /\
             rc_has J G p (RGround r q) ==>
     cx_has J G (CUse r q p) RNat) /\
  (!G p q A. cx_has J G p A /\ cx_has J G q A ==> cx_has J G (CAlt p q) A) /\
  (!G p q A B. cx_has J G p A /\ cx_has J (A::G) q (rc_tren SUC B) ==>
     cx_has J G (CBind p q) B)
End

Definition cx_sub_def[simp]:
  cx_sub f (CReturn t) = CReturn (rc_sub f t) /\
  cx_sub f (CAwait r q) = CAwait (rc_sub f r) (rc_sub f q) /\
  cx_sub f (CUse r q t) = CUse (rc_sub f r) (rc_sub f q) (rc_sub f t) /\
  cx_sub f (CAlt p q) = CAlt (cx_sub f p) (cx_sub f q) /\
  cx_sub f (CBind p q) = CBind (cx_sub f p) (cx_sub (rc_lift f) q)
End

Theorem cx_lift_shift:
  rc_lift f o SUC = rc_ren SUC o f
Proof
  simp[FUN_EQ_THM]
QED
Theorem cx_shift_sub:
  rc_tsub (rc_lift s) (rc_tren SUC A) = rc_tren SUC (rc_tsub s A)
Proof
  simp[rc_tsub_tren,rc_tren_tsub,cx_lift_shift]
QED
Theorem cx_substitution:
  !G p A. cx_has J G p A ==> !D s. rc_subok J D G s ==>
    cx_has J D (cx_sub s p) (rc_tsub s A)
Proof
  ho_match_mp_tac cx_has_ind >> simp[] >> rpt strip_tac
  >- metis_tac[cx_has_rules,rc_substitution]
  >- metis_tac[cx_has_rules,rc_substitution,rc_tsub_def]
  >- metis_tac[cx_has_rules,rc_substitution,rc_tsub_def]
  >- metis_tac[cx_has_rules]
  >> metis_tac[cx_has_rules,rc_subok_up,cx_shift_sub]
QED

(* Different source tuples have different machine addresses. The projected
   proof handle is part of the regraft address and its receipt. *)
Definition cx_key_def:
  cx_key r q = npair r q
End
Definition cx_spend_def:
  cx_spend r q v = npair r (npair q v)
End
Theorem cx_spend_injective[simp]:
  (cx_spend r q v = cx_spend r' q' v') <=> r = r' /\ q = q' /\ v = v'
Proof
  simp[cx_spend_def]
QED

Definition cx_exec_def:
  cx_exec H (CReturn t) e s = dexec H (DReturn (DLit (rc_eval e t))) [] s /\
  cx_exec H (CAwait r q) e s =
    dexec H (DCall DAwait (DLit (cx_key (rc_eval e r) (rc_eval e q)))) [] s /\
  cx_exec H (CUse r q t) e s =
    dexec H (DCall DRegraft (DLit (cx_spend (rc_eval e r) (rc_eval e q) (rc_eval e t)))) [] s /\
  cx_exec H (CAlt p q) e s =
    dprefix (Arm F) (cx_exec H p e s) ++ dprefix (Arm T) (cx_exec H q e s) /\
  cx_exec H (CBind p q) e s =
    FLAT (MAP (dnext (λw v. cx_exec H q (rc_cons v e) w)) (cx_exec H p e s))
End
Definition cx_run_def:
  cx_run H p e s tr w r <=> MEM (tr,w,r) (cx_exec H p e s)
End
Theorem cx_run_alt:
  cx_run H (CAlt p q) e s t w z <=>
    (?u. t = Arm F::u /\ cx_run H p e s u w z) \/
    (?u. t = Arm T::u /\ cx_run H q e s u w z)
Proof
  simp[cx_run_def,cx_exec_def,dprefix_def,member_prefix]
QED
Theorem cx_run_bind:
  cx_run H (CBind p q) e s t z y <=>
   (?a w v b. cx_run H p e s a w (Returned v) /\
               cx_run H q (rc_cons v e) w b z y /\ t = a ++ b) \/
   ((!v. y <> Returned v) /\ cx_run H p e s t z y)
Proof
  simp[cx_run_def,cx_exec_def,MEM_FLAT,MEM_MAP,EXISTS_PROD,PULL_EXISTS,dnext_observe] >>
  metis_tac[]
QED

Theorem cx_env_sub_lift:
  rc_eval (rc_cons x e) o rc_lift f = rc_cons x (rc_eval e o f)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_eval_ren]
QED
Theorem cx_execution_substitution:
  !p f e s. cx_exec H (cx_sub f p) e s = cx_exec H p (rc_eval e o f) s
Proof
  Induct >> simp[cx_exec_def,rc_eval_sub,cx_env_sub_lift]
QED

(* A successful await admits a returned evidence handle. The second field
   of Granted records the primitive's proof/receipt id in the execution. *)
Definition cx_law_def:
  cx_law J H <=>
    !w r q w' v cert. H w DAwait (cx_key r q) = (w',Granted v cert) ==> J r q v
End

Definition cx_valid_mark_def:
  cx_valid_mark J m =
    case m of
      Performed DRegraft n resp => J (nfst n) (nfst (nsnd n)) (nsnd (nsnd n))
    | Performed DAwait n (Granted v cert) => J (nfst n) (nsnd n) v
    | _ => T
End
Definition cx_post_def:
  cx_post J e A (Returned v) = rc_sem_type J e A v /\
  cx_post J e A (Parked ticket) = T /\
  cx_post J e A (Refused reason) = T /\
  cx_post J e A BadScope = F
End

Theorem cx_await_sound:
  cx_law J H /\ cx_run H (CAwait r q) e s t w y ==>
    EVERY (cx_valid_mark J) t /\ cx_post J e (RGround r q) y
Proof
  simp[cx_run_def,cx_exec_def,dexec_def,dget_def] >>
  Cases_on `H s DAwait (cx_key (rc_eval e r) (rc_eval e q))` >>
  Cases_on `r'` >> simp[outcome_of_def,cx_post_def] >>
  rw[cx_law_def,cx_valid_mark_def] >> gvs[cx_key_def] >> metis_tac[]
QED

Theorem cx_use_sound:
  J (rc_eval e r) (rc_eval e q) (rc_eval e p) /\
  cx_run H (CUse r q p) e s t w y ==>
    EVERY (cx_valid_mark J) t /\ cx_post J e RNat y
Proof
  simp[cx_run_def,cx_exec_def,dexec_def,dget_def] >>
  Cases_on `H s DRegraft (cx_spend (rc_eval e r) (rc_eval e q) (rc_eval e p))` >>
  Cases_on `r'` >> simp[outcome_of_def,cx_post_def] >>
  rw[cx_valid_mark_def] >> gvs[cx_spend_def]
QED

Theorem cx_post_shift:
  cx_post J (rc_cons v e) (rc_tren SUC B) y = cx_post J e B y
Proof
  Cases_on `y` >> simp[cx_post_def,rc_sem_type_ren]
QED
Theorem cx_post_stopped:
  (!v. y <> Returned v) ==> (cx_post J e A y = (y <> BadScope))
Proof
  Cases_on `y` >> simp[cx_post_def]
QED

Theorem cx_effect_soundness:
  !G p A. cx_has J G p A ==>
    !e s t w y. cx_law J H /\ rc_sem_env J G e /\ cx_run H p e s t w y ==>
      EVERY (cx_valid_mark J) t /\ cx_post J e A y
Proof
  ho_match_mp_tac cx_has_ind >> rpt conj_tac
  >- (simp[cx_run_def,cx_exec_def,dexec_def,dget_def] >> rw[cx_post_def] >>
      metis_tac[rc_soundness])
  >- metis_tac[cx_await_sound]
  >- metis_tac[cx_use_sound,rc_grounded_term_requires_evidence]
  >- (simp[cx_run_alt] >> rw[] >> gvs[cx_valid_mark_def] >> metis_tac[])
  >> simp[cx_run_bind] >> rw[] >> gvs[EVERY_APPEND] >>
     metis_tac[rc_sem_env_def,rc_env_tail,rc_cons_def,cx_post_def,cx_post_shift,cx_post_stopped]
QED

(* This is a fail-closed adapter for a proposer of state changes. Unchecked
   or deauthorized proposals have no effect on the current world. *)
Definition cx_guard_def:
  cx_guard J can H s cmd n =
    if cmd = DRegraft /\
       ~(J (nfst n) (nfst (nsnd n)) (nsnd (nsnd n)) /\
         can s (nfst n) (nfst (nsnd n)) (nsnd (nsnd n)))
    then (s,Denied 0)
    else let (w,a) = H s cmd n in
         case a of Granted v cert =>
           if cmd = DAwait /\ ~J (nfst n) (nsnd n) v then (s,Denied 0) else (w,a)
         | _ => (w,a)
End
Theorem cx_guard_law:
  cx_law J (cx_guard J can H)
Proof
  rw[cx_law_def,cx_guard_def,cx_key_def] >>
  Cases_on `H w DAwait (r *, q)` >> Cases_on `r'` >> gvs[AllCaseEqs()]
QED
Theorem cx_revoked_use:
  ~can s r q p ==>
    cx_guard J can H s DRegraft (cx_spend r q p) = (s,Denied 0)
Proof
  simp[cx_guard_def,cx_spend_def]
QED

Definition cx_client_def:
  cx_client r q =
    CBind (CAwait r q)
      (CUse (rc_ren SUC r) (rc_ren SUC q) (RVar 0))
End
Theorem cx_client_typed:
  rc_has J G r RNat /\ rc_has J G q RNat ==> cx_has J G (cx_client r q) RNat
Proof
  rw[cx_client_def] >>
  `cx_has J G (CAwait r q) (RGround r q)` by metis_tac[cx_has_rules] >>
  `rc_has J (RGround r q::G) (rc_ren SUC r) RNat /\
   rc_has J (RGround r q::G) (rc_ren SUC q) RNat`
    by metis_tac[rc_weakening,rc_tren_def] >>
  `rc_lookup (RGround r q::G) 0 =
     SOME (RGround (rc_ren SUC r) (rc_ren SUC q))` by simp[] >>
  `rc_has J (RGround r q::G) (RVar 0)
     (RGround (rc_ren SUC r) (rc_ren SUC q))` by metis_tac[rc_has_rules] >>
  `cx_has J (RGround r q::G) (CUse (rc_ren SUC r) (rc_ren SUC q) (RVar 0))
       RNat` by metis_tac[cx_has_rules] >>
  metis_tac[cx_has_rules,rc_tren_def]
QED

Theorem cx_client_runs_after_await:
  H s DAwait (cx_key (rc_eval e r) (rc_eval e q)) = (u,Granted v cert) ==>
  cx_exec H (cx_client r q) e s =
    dprefix (Performed DAwait (cx_key (rc_eval e r) (rc_eval e q)) (Granted v cert))
      (dexec H (DCall DRegraft (DLit (cx_spend (rc_eval e r) (rc_eval e q) v))) [] u)
Proof
  simp[cx_client_def,cx_exec_def,dexec_def,dget_def,rc_eval_ren,dnext_def,
       dprefix_def,outcome_of_def]
QED

Theorem cx_client_parks_before_use:
  H s DAwait (cx_key r q) = (u,Deferred ticket) ==>
  cx_exec H (cx_client (RLit r) (RLit q)) e s =
    [([Performed DAwait (cx_key r q) (Deferred ticket)],u,Parked ticket)]
Proof
  simp[cx_exec_def,cx_client_def,dexec_def,dget_def,dnext_def,outcome_of_def]
QED

Theorem cx_client_rejects_wrong_handle:
  H s DAwait (cx_key r q) = (u,Granted v cert) /\ ~J r q v ==>
  cx_exec (cx_guard J can H) (cx_client (RLit r) (RLit q)) e s =
    [([Performed DAwait (cx_key r q) (Denied 0)],s,Refused 0)]
Proof
  simp[cx_key_def,cx_exec_def,cx_client_def,dexec_def,dget_def,dnext_def,
       outcome_of_def,cx_guard_def]
QED

Theorem cx_client_refuses_at_returned_world:
  H s DAwait (cx_key r q) = (u,Granted v cert) /\ J r q v /\ ~can u r q v ==>
  cx_exec (cx_guard J can H) (cx_client (RLit r) (RLit q)) e s =
    [([Performed DAwait (cx_key r q) (Granted v cert);
       Performed DRegraft (cx_spend r q v) (Denied 0)],u,Refused 0)]
Proof
  simp[cx_key_def,cx_spend_def,cx_exec_def,cx_client_def,dexec_def,dget_def,
       dnext_def,dprefixes_def,outcome_of_def,cx_guard_def]
QED

Theorem cx_client_accepts_at_returned_world:
  H s DAwait (cx_key r q) = (u,Granted v cert) /\ J r q v /\ can u r q v /\
  H u DRegraft (cx_spend r q v) = (w,Granted answer receipt) ==>
  cx_exec (cx_guard J can H) (cx_client (RLit r) (RLit q)) e s =
    [([Performed DAwait (cx_key r q) (Granted v cert);
       Performed DRegraft (cx_spend r q v) (Granted answer receipt)],w,Returned answer)]
Proof
  simp[cx_key_def,cx_spend_def,cx_exec_def,cx_client_def,dexec_def,dget_def,
       dnext_def,dprefixes_def,outcome_of_def,cx_guard_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "contextualDynamics");
