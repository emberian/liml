Theory residentCalculus
Ancestors
  list option arithmetic combin

(* Newest variable is zero. A telescope entry is written in the context
   preceding it. RGround's two indices are ordinary object-language terms. *)
Datatype:
  rc_term = RVar num | RLit num | RAdd rc_term rc_term | RLet rc_term rc_term
          | RKnown num num num | RSeal rc_term rc_term rc_term
End
Datatype:
  rc_ty = RNat | RGround rc_term rc_term
End

Definition rc_cons_def[simp]:
  rc_cons x e 0 = x /\ rc_cons x e (SUC n) = e n
End
Definition rc_up_def[simp]:
  rc_up f 0 = 0 /\ rc_up f (SUC n) = SUC (f n)
End
Definition rc_ren_def[simp]:
  rc_ren f (RVar x) = RVar (f x) /\
  rc_ren f (RLit n) = RLit n /\
  rc_ren f (RAdd a b) = RAdd (rc_ren f a) (rc_ren f b) /\
  rc_ren f (RLet a b) = RLet (rc_ren f a) (rc_ren (rc_up f) b) /\
  rc_ren f (RKnown r q t) = RKnown r q t /\
  rc_ren f (RSeal r q p) = RSeal (rc_ren f r) (rc_ren f q) (rc_ren f p)
End
Definition rc_lift_def[simp]:
  rc_lift s 0 = RVar 0 /\ rc_lift s (SUC n) = rc_ren SUC (s n)
End
Definition rc_sub_def[simp]:
  rc_sub s (RVar x) = s x /\
  rc_sub s (RLit n) = RLit n /\
  rc_sub s (RAdd a b) = RAdd (rc_sub s a) (rc_sub s b) /\
  rc_sub s (RLet a b) = RLet (rc_sub s a) (rc_sub (rc_lift s) b) /\
  rc_sub s (RKnown r q t) = RKnown r q t /\
  rc_sub s (RSeal r q p) = RSeal (rc_sub s r) (rc_sub s q) (rc_sub s p)
End
Definition rc_tsub_def[simp]:
  rc_tsub s RNat = RNat /\
  rc_tsub s (RGround r q) = RGround (rc_sub s r) (rc_sub s q)
End
Definition rc_tren_def[simp]:
  rc_tren f RNat = RNat /\
  rc_tren f (RGround r q) = RGround (rc_ren f r) (rc_ren f q)
End
Definition rc_one_def:
  rc_one a = rc_cons a RVar
End

Theorem rc_up_comp[local]:
  rc_up g o rc_up f = rc_up (g o f)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_ren_comp:
  !t f g. rc_ren g (rc_ren f t) = rc_ren (g o f) t
Proof
  Induct >> simp[rc_up_comp]
QED
Theorem rc_up_id[local]:
  rc_up I = I
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_ren_id[simp]:
  !t. rc_ren I t = t
Proof
  Induct >> simp[rc_up_id]
QED
Theorem rc_up_shift[local]:
  rc_up f o SUC = SUC o f
Proof
  simp[FUN_EQ_THM]
QED
Theorem rc_ren_lift[local]:
  rc_ren (rc_up f) o rc_lift s = rc_lift (rc_ren f o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_ren_comp,rc_up_shift]
QED
Theorem rc_ren_sub:
  !t f s. rc_ren f (rc_sub s t) = rc_sub (rc_ren f o s) t
Proof
  Induct >> simp[rc_ren_lift]
QED
Theorem rc_lift_up[local]:
  rc_lift s o rc_up f = rc_lift (s o f)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_sub_ren:
  !t s f. rc_sub s (rc_ren f t) = rc_sub (s o f) t
Proof
  Induct >> simp[rc_lift_up]
QED
Theorem rc_lift_shift[local]:
  rc_lift s o SUC = rc_ren SUC o s
Proof
  simp[FUN_EQ_THM]
QED
Theorem rc_lift_comp[local]:
  rc_sub (rc_lift d) o rc_lift s = rc_lift (rc_sub d o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_sub_ren,rc_ren_sub,rc_lift_shift]
QED
Theorem rc_sub_comp:
  !t s d. rc_sub d (rc_sub s t) = rc_sub (rc_sub d o s) t
Proof
  Induct >> simp[rc_lift_comp]
QED
Theorem rc_lift_id[local]:
  rc_lift RVar = RVar
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_sub_id[simp]:
  !t. rc_sub RVar t = t
Proof
  Induct >> simp[rc_lift_id]
QED
Theorem rc_tsub_id[simp]:
  rc_tsub RVar A = A
Proof
  Cases_on `A` >> simp[]
QED
Theorem rc_tsub_comp:
  rc_tsub d (rc_tsub s A) = rc_tsub (rc_sub d o s) A
Proof
  Cases_on `A` >> simp[rc_sub_comp]
QED
Theorem rc_tren_comp:
  rc_tren g (rc_tren f A) = rc_tren (g o f) A
Proof
  Cases_on `A` >> simp[rc_ren_comp]
QED
Theorem rc_tsub_tren:
  rc_tsub s (rc_tren f A) = rc_tsub (s o f) A
Proof
  Cases_on `A` >> simp[rc_sub_ren]
QED
Theorem rc_tren_tsub:
  rc_tren f (rc_tsub s A) = rc_tsub (rc_ren f o s) A
Proof
  Cases_on `A` >> simp[rc_ren_sub]
QED
Theorem rc_cancel_shift[local]:
  rc_sub (rc_one a) o (rc_ren SUC o s) = s
Proof
  `rc_one a o SUC = RVar` by simp[rc_one_def,FUN_EQ_THM] >>
  simp[FUN_EQ_THM,rc_sub_ren]
QED
Theorem rc_one_natural:
  rc_sub s o rc_one a = rc_sub (rc_one (rc_sub s a)) o rc_lift s
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_one_def,rc_sub_ren] >>
  `rc_cons (rc_sub s a) RVar o SUC = RVar` by simp[FUN_EQ_THM] >> simp[]
QED
Theorem rc_one_ren[local]:
  rc_ren f o rc_one a = rc_one (rc_ren f a) o rc_up f
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Definition rc_lookup_def[simp]:
  rc_lookup [] i = NONE /\
  rc_lookup (A::G) 0 = SOME (rc_tren SUC A) /\
  rc_lookup (A::G) (SUC i) = OPTION_MAP (rc_tren SUC) (rc_lookup G i)
End

Inductive rc_has:
  (!G i A. rc_lookup G i = SOME A ==> rc_has J G (RVar i) A) /\
  (!G n. rc_has J G (RLit n) RNat) /\
  (!G a b. rc_has J G a RNat /\ rc_has J G b RNat ==>
     rc_has J G (RAdd a b) RNat) /\
  (!G r q p. J r q p ==>
     rc_has J G (RKnown r q p) (RGround (RLit r) (RLit q))) /\
  (!G r q p. rc_has J G r RNat /\ rc_has J G q RNat /\ rc_has J G p (RGround r q) ==>
     rc_has J G (RSeal r q p) (RGround r q)) /\
  (!G t u A B. rc_has J G t A /\ rc_has J (A::G) u B ==>
     rc_has J G (RLet t u) (rc_tsub (rc_one t) B))
End

Definition rc_wft_def[simp]:
  rc_wft J G RNat = T /\
  rc_wft J G (RGround r q) = (rc_has J G r RNat /\ rc_has J G q RNat)
End
Definition rc_wfctx_def[simp]:
  rc_wfctx J [] = T /\
  rc_wfctx J (A::G) = (rc_wfctx J G /\ rc_wft J G A)
End

Definition rc_renok_def:
  rc_renok D G f <=>
    !i A. rc_lookup G i = SOME A ==> rc_lookup D (f i) = SOME (rc_tren f A)
End
Definition rc_subok_def:
  rc_subok J D G s <=>
    !i A. rc_lookup G i = SOME A ==> rc_has J D (s i) (rc_tsub s A)
End

Theorem rc_renok_up:
  rc_renok D G f ==> rc_renok (rc_tren f A::D) (A::G) (rc_up f)
Proof
  rw[rc_renok_def] >> Cases_on `i` >> fs[rc_tren_comp,rc_up_shift] >>
  gvs[AllCaseEqs(),rc_tren_comp,rc_up_shift] >> metis_tac[rc_tren_comp]
QED
Theorem rc_tren_open:
  rc_tren f (rc_tsub (rc_one a) B) =
  rc_tsub (rc_one (rc_ren f a)) (rc_tren (rc_up f) B)
Proof
  simp[rc_tren_tsub,rc_tsub_tren,rc_one_ren]
QED
Theorem rc_renaming:
  !G t A. rc_has J G t A ==>
    !D f. rc_renok D G f ==> rc_has J D (rc_ren f t) (rc_tren f A)
Proof
  ho_match_mp_tac rc_has_ind >> simp[] >> rpt strip_tac
  >- metis_tac[rc_renok_def,rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >> simp[rc_tren_open] >> metis_tac[rc_has_rules,rc_renok_up]
QED
Theorem rc_weakening:
  rc_has J G t B ==> rc_has J (A::G) (rc_ren SUC t) (rc_tren SUC B)
Proof
  strip_tac >> irule rc_renaming >> simp[rc_renok_def] >> metis_tac[]
QED
Theorem rc_subok_up:
  rc_subok J D G s ==> rc_subok J (rc_tsub s A::D) (A::G) (rc_lift s)
Proof
  rw[rc_subok_def] >> Cases_on `i`
  >- (gvs[] >> irule (CONJUNCT1 (SPEC_ALL rc_has_rules)) >>
      simp[rc_tsub_tren,rc_tren_tsub,rc_lift_shift])
  >> Cases_on `rc_lookup G n` >> gvs[rc_tsub_tren,rc_lift_shift] >>
     ONCE_REWRITE_TAC[GSYM rc_tren_tsub] >> irule rc_weakening >> metis_tac[]
QED
Theorem rc_tsub_open:
  rc_tsub s (rc_tsub (rc_one t) B) =
  rc_tsub (rc_one (rc_sub s t)) (rc_tsub (rc_lift s) B)
Proof
  simp[rc_tsub_comp,rc_one_natural]
QED
Theorem rc_substitution:
  !G t A. rc_has J G t A ==>
    !D s. rc_subok J D G s ==> rc_has J D (rc_sub s t) (rc_tsub s A)
Proof
  ho_match_mp_tac rc_has_ind >> simp[] >> rpt strip_tac
  >- metis_tac[rc_subok_def]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >> simp[rc_tsub_open] >> metis_tac[rc_has_rules,rc_subok_up]
QED
Theorem rc_identity_substitution:
  rc_subok J G G RVar
Proof
  simp[rc_subok_def,rc_has_rules]
QED
Theorem rc_compose_substitutions:
  rc_subok J E D d /\ rc_subok J D G s ==> rc_subok J E G (rc_sub d o s)
Proof
  simp[rc_subok_def] >> metis_tac[rc_substitution,rc_subok_def,rc_tsub_comp]
QED

Definition rc_eval_def[simp]:
  rc_eval e (RVar i) = e i /\
  rc_eval e (RLit n) = n /\
  rc_eval e (RAdd a b) = rc_eval e a + rc_eval e b /\
  rc_eval e (RLet a b) = rc_eval (rc_cons (rc_eval e a) e) b /\
  rc_eval e (RKnown r q p) = p /\
  rc_eval e (RSeal r q p) = rc_eval e p
End
Theorem rc_env_ren_up[local]:
  rc_cons x e o rc_up f = rc_cons x (e o f)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_eval_ren:
  !t e f. rc_eval e (rc_ren f t) = rc_eval (e o f) t
Proof
  Induct >> simp[rc_env_ren_up]
QED
Theorem rc_env_tail[simp]:
  rc_cons x e o SUC = e
Proof
  simp[FUN_EQ_THM]
QED
Theorem rc_env_sub_lift[local]:
  rc_eval (rc_cons x e) o rc_lift s = rc_cons x (rc_eval e o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_eval_ren]
QED
Theorem rc_eval_sub:
  !t e s. rc_eval e (rc_sub s t) = rc_eval (rc_eval e o s) t
Proof
  Induct >> simp[rc_env_sub_lift]
QED
Theorem rc_env_one[local]:
  rc_eval e o rc_one t = rc_cons (rc_eval e t) e
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED
Definition rc_sem_type_def[simp]:
  rc_sem_type J e RNat x = T /\
  rc_sem_type J e (RGround r q) x = J (rc_eval e r) (rc_eval e q) x
End
Definition rc_sem_env_def[simp]:
  rc_sem_env J [] e = T /\
  rc_sem_env J (A::G) e =
    (rc_sem_env J G (e o SUC) /\ rc_sem_type J (e o SUC) A (e 0))
End
Theorem rc_sem_type_sub:
  rc_sem_type J e (rc_tsub s A) x = rc_sem_type J (rc_eval e o s) A x
Proof
  Cases_on `A` >> simp[rc_eval_sub]
QED
Theorem rc_sem_type_ren:
  rc_sem_type J e (rc_tren f A) x = rc_sem_type J (e o f) A x
Proof
  Cases_on `A` >> simp[rc_eval_ren]
QED
Theorem rc_lookup_sound:
  !G i A e. rc_sem_env J G e /\ rc_lookup G i = SOME A ==>
    rc_sem_type J e A (e i)
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[rc_sem_type_ren] >>
  rpt strip_tac >> gvs[AllCaseEqs(),rc_sem_type_ren] >>
  first_x_assum (qspecl_then [`n`,`z`,`e o SUC`] mp_tac) >> simp[]
QED
Theorem rc_soundness:
  !G t A. rc_has J G t A ==> !e. rc_sem_env J G e ==>
    rc_sem_type J e A (rc_eval e t)
Proof
  ho_match_mp_tac rc_has_ind >> simp[rc_sem_type_sub,rc_env_one] >>
  metis_tac[rc_lookup_sound,rc_sem_env_def,rc_env_tail,rc_cons_def]
QED
Theorem rc_grounded_term_requires_evidence:
  rc_has J G t (RGround r q) /\ rc_sem_env J G e ==>
    J (rc_eval e r) (rc_eval e q) (rc_eval e t)
Proof
  metis_tac[rc_soundness,rc_sem_type_def]
QED

Theorem rc_open_typed:
  rc_has J G a A ==> rc_subok J G (A::G) (rc_one a)
Proof
  strip_tac >> rw[rc_subok_def] >> Cases_on `i` >>
  `rc_one a o SUC = RVar` by simp[FUN_EQ_THM,rc_one_def]
  >- gvs[rc_tsub_tren,rc_one_def]
  >> Cases_on `rc_lookup G n` >> gvs[rc_tsub_tren,rc_one_def] >>
     metis_tac[rc_has_rules]
QED
Theorem rc_wft_sub:
  rc_subok J D G s /\ rc_wft J G A ==> rc_wft J D (rc_tsub s A)
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_substitution,rc_tsub_def]
QED
Theorem rc_wft_weaken:
  rc_wft J G A ==> rc_wft J (B::G) (rc_tren SUC A)
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_weakening,rc_tren_def]
QED
Theorem rc_lookup_formed:
  !G i A. rc_wfctx J G /\ rc_lookup G i = SOME A ==> rc_wft J G A
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[rc_wft_weaken]
QED
Theorem rc_type_validity:
  !G t A. rc_has J G t A ==> rc_wfctx J G ==> rc_wft J G A
Proof
  ho_match_mp_tac rc_has_strongind >> simp[] >>
  metis_tac[rc_lookup_formed,rc_has_rules,rc_wft_sub,rc_open_typed,rc_wfctx_def]
QED

(* A telescope with an actual dependent cell. Substituting a second root
   with the same numerical answer must still provide the receipt at that root. *)
Definition rc_request_context_def:
  rc_request_context q = [RGround (RVar 0) (RLit q); RNat]
End
Definition rc_request_at_def:
  rc_request_at r q p = rc_cons (RKnown r q p) (rc_cons (RLit r) RVar)
End
Theorem rc_request_formation:
  rc_wfctx J (rc_request_context q)
Proof
  simp[rc_request_context_def] >> metis_tac[rc_has_rules,rc_lookup_def,rc_tren_def]
QED
Theorem rc_lookup_one[simp]:
  rc_lookup (B::G) 1 = OPTION_MAP (rc_tren SUC) (rc_lookup G 0)
Proof
  REWRITE_TAC[ONE,rc_lookup_def]
QED
Theorem rc_cons_one[simp]:
  rc_cons x f 1 = f 0
Proof
  REWRITE_TAC[ONE,rc_cons_def]
QED
Theorem rc_request_substitution:
  J r q p ==> rc_subok J [] (rc_request_context q) (rc_request_at r q p)
Proof
  rw[rc_subok_def,rc_request_context_def,rc_request_at_def] >>
  Cases_on `i` >> gvs[]
  >- simp[Once rc_has_cases]
  >> Cases_on `n` >> gvs[] >> simp[Once rc_has_cases]
QED
Theorem rc_request_payload:
  rc_has J (rc_request_context q)
    (RSeal (RVar 1) (RLit q) (RVar 0)) (RGround (RVar 1) (RLit q))
Proof
  simp[rc_request_context_def] >>
  irule (List.nth(CONJUNCTS (SPEC_ALL rc_has_rules),4)) >>
  simp[rc_has_rules] >> conj_tac >> irule (CONJUNCT1 (SPEC_ALL rc_has_rules)) >>
  simp[ONE]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentCalculus");
