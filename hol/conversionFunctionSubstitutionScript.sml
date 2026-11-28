Theory conversionFunctionSubstitution
Ancestors
  conversionFunction list option arithmetic combin

(* The newest variable has index zero. Address and script constants carry
   their own coordinate namespace, disjoint from the variables bound here. *)
Definition cfb_up_def[simp]:
  cfb_up f 0 = 0 ∧ cfb_up f (SUC i) = SUC (f i)
End

Definition cfb_ren_def[simp]:
  cfb_ren f (FCVar i) = FCVar (f i) ∧
  cfb_ren f (FCLam A b) = FCLam A (cfb_ren (cfb_up f) b) ∧
  cfb_ren f (FCApp t u) = FCApp (cfb_ren f t) (cfb_ren f u) ∧
  cfb_ren f (FCScript p) = FCScript p ∧
  cfb_ren f (FCAddr a) = FCAddr a ∧
  cfb_ren f (FCDo t a) = FCDo (cfb_ren f t) a ∧
  cfb_ren f (FCSeq t u) = FCSeq (cfb_ren f t) (cfb_ren f u) ∧
  cfb_ren f (FCIf t i j u v) = FCIf (cfb_ren f t) i j (cfb_ren f u) (cfb_ren f v)
End

Definition cfb_lift_def[simp]:
  cfb_lift s 0 = FCVar 0 ∧ cfb_lift s (SUC i) = cfb_ren SUC (s i)
End

Definition cfb_sub_def[simp]:
  cfb_sub s (FCVar i) = s i ∧
  cfb_sub s (FCLam A b) = FCLam A (cfb_sub (cfb_lift s) b) ∧
  cfb_sub s (FCApp t u) = FCApp (cfb_sub s t) (cfb_sub s u) ∧
  cfb_sub s (FCScript p) = FCScript p ∧
  cfb_sub s (FCAddr a) = FCAddr a ∧
  cfb_sub s (FCDo t a) = FCDo (cfb_sub s t) a ∧
  cfb_sub s (FCSeq t u) = FCSeq (cfb_sub s t) (cfb_sub s u) ∧
  cfb_sub s (FCIf t i j u v) = FCIf (cfb_sub s t) i j (cfb_sub s u) (cfb_sub s v)
End

Definition cfb_one_def[simp]:
  cfb_one u 0 = u ∧ cfb_one u (SUC i) = FCVar i
End

Definition cfb_open_def:
  cfb_open u b = cfb_sub (cfb_one u) b
End

Theorem cfb_up_comp[local]:
  cfb_up g o cfb_up f = cfb_up (g o f)
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem cfb_ren_comp:
  ∀t f g. cfb_ren g (cfb_ren f t) = cfb_ren (g o f) t
Proof Induct >> simp[cfb_up_comp]
QED

Theorem cfb_up_id[local]:
  cfb_up I = I
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem cfb_ren_id[simp]:
  ∀t. cfb_ren I t = t
Proof Induct >> simp[cfb_up_id]
QED

Theorem cfb_up_shift[local]:
  cfb_up f o SUC = SUC o f
Proof simp[FUN_EQ_THM]
QED

Theorem cfb_ren_lift[local]:
  cfb_ren (cfb_up f) o cfb_lift s = cfb_lift (cfb_ren f o s)
Proof simp[FUN_EQ_THM] >> Cases >> simp[cfb_ren_comp,cfb_up_shift]
QED

Theorem cfb_ren_sub:
  ∀t f s. cfb_ren f (cfb_sub s t) = cfb_sub (cfb_ren f o s) t
Proof Induct >> simp[cfb_ren_lift]
QED

Theorem cfb_lift_up[local]:
  cfb_lift s o cfb_up f = cfb_lift (s o f)
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem cfb_sub_ren:
  ∀t s f. cfb_sub s (cfb_ren f t) = cfb_sub (s o f) t
Proof Induct >> simp[cfb_lift_up]
QED

Theorem cfb_lift_shift[local]:
  cfb_lift s o SUC = cfb_ren SUC o s
Proof simp[FUN_EQ_THM]
QED

Theorem cfb_lift_comp[local]:
  cfb_sub (cfb_lift d) o cfb_lift s = cfb_lift (cfb_sub d o s)
Proof simp[FUN_EQ_THM] >> Cases >> simp[cfb_sub_ren,cfb_ren_sub,cfb_lift_shift]
QED

Theorem cfb_sub_comp:
  ∀t s d. cfb_sub d (cfb_sub s t) = cfb_sub (cfb_sub d o s) t
Proof Induct >> simp[cfb_lift_comp]
QED

Theorem cfb_lift_id[local]:
  cfb_lift FCVar = FCVar
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem cfb_sub_id[simp]:
  ∀t. cfb_sub FCVar t = t
Proof Induct >> simp[cfb_lift_id]
QED

Theorem cfb_open_naturality:
  cfb_sub s (cfb_open u t) = cfb_open (cfb_sub s u) (cfb_sub (cfb_lift s) t)
Proof
  simp[cfb_open_def,cfb_sub_comp] >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM] >> Cases >> simp[cfb_sub_ren] >>
  `cfb_one (cfb_sub s u) o SUC = FCVar` by simp[FUN_EQ_THM] >> simp[]
QED

Definition cfb_renok_def:
  cfb_renok G D f ⇔ ∀i A. oEL i G = SOME A ⇒ oEL (f i) D = SOME A
End

Definition cfb_subok_def:
  cfb_subok G D s ⇔ ∀i A. oEL i G = SOME A ⇒ fc_infer D (s i) = SOME A
End

Theorem cfb_renok_up:
  cfb_renok G D f ⇒ cfb_renok (B::G) (B::D) (cfb_up f)
Proof rw[cfb_renok_def] >> Cases_on `i` >> gvs[oEL_def]
QED

Theorem cfb_renaming:
  ∀t G D f A. fc_infer G t = SOME A ∧ cfb_renok G D f ⇒
      fc_infer D (cfb_ren f t) = SOME A
Proof
  Induct >> rw[fc_infer_def, AllCaseEqs()] >>
  gvs[AllCaseEqs()] >> metis_tac[cfb_renok_up,cfb_renok_def]
QED

Theorem cfb_weakening:
  fc_infer G t = SOME A ⇒ fc_infer (B::G) (cfb_ren SUC t) = SOME A
Proof
  strip_tac >> irule cfb_renaming >> qexists_tac `G` >>
  simp[cfb_renok_def,oEL_def]
QED

Theorem cfb_subok_lift:
  cfb_subok G D s ⇒ cfb_subok (B::G) (B::D) (cfb_lift s)
Proof
  rw[cfb_subok_def] >> Cases_on `i` >> gvs[fc_infer_def,oEL_def] >>
  metis_tac[cfb_weakening]
QED

Theorem cfb_substitution:
  ∀t G D s A. fc_infer G t = SOME A ∧ cfb_subok G D s ⇒
      fc_infer D (cfb_sub s t) = SOME A
Proof
  Induct >> rw[fc_infer_def, AllCaseEqs()] >>
  gvs[AllCaseEqs()] >> metis_tac[cfb_subok_lift,cfb_subok_def]
QED

Theorem cfb_open_typed:
  fc_infer G u = SOME A ∧ fc_infer (A::G) b = SOME B ⇒
  fc_infer G (cfb_open u b) = SOME B
Proof
  rw[cfb_open_def] >> irule cfb_substitution >> qexists_tac `A::G` >>
  simp[cfb_subok_def] >> Cases >> simp[oEL_def,fc_infer_def]
QED

(* Exact transport of inference includes failure. A single well-typed
   opening satisfies the stronger hypothesis even for an ill-typed body. *)
Theorem cfb_up_exact[local]:
  (∀i. oEL (f i) D = oEL i G) ⇒ ∀i. oEL (cfb_up f i) (A::D) = oEL i (A::G)
Proof strip_tac >> Cases >> simp[oEL_def]
QED

Theorem cfb_ren_exact:
  ∀t G D f. (∀i. oEL (f i) D = oEL i G) ⇒
    fc_infer D (cfb_ren f t) = fc_infer G t
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[fc_infer_def] >> metis_tac[cfb_up_exact]
QED

Theorem cfb_weaken_exact:
  fc_infer (A::G) (cfb_ren SUC t) = fc_infer G t
Proof irule cfb_ren_exact >> simp[oEL_def]
QED

Theorem cfb_lift_exact[local]:
  (∀i. fc_infer D (s i) = oEL i G) ⇒
    ∀i. fc_infer (A::D) (cfb_lift s i) = oEL i (A::G)
Proof
  strip_tac >> Cases >> simp[oEL_def,fc_infer_def,cfb_weaken_exact]
QED

Theorem cfb_sub_exact:
  ∀t G D s. (∀i. fc_infer D (s i) = oEL i G) ⇒
    fc_infer D (cfb_sub s t) = fc_infer G t
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[fc_infer_def] >> metis_tac[cfb_lift_exact]
QED

Theorem cfb_open_exact:
  fc_infer G u = SOME A ⇒ fc_infer G (cfb_open u b) = fc_infer (A::G) b
Proof
  rw[cfb_open_def] >> irule cfb_sub_exact >> Cases >> simp[fc_infer_def,oEL_def]
QED

Theorem cfb_beta_inference:
  fc_infer G u = SOME A ⇒
    fc_infer G (FCApp (FCLam A b) u) = fc_infer G (cfb_open u b)
Proof
  strip_tac >>
  `fc_infer G (cfb_open u b) = fc_infer (A::G) b` by metis_tac[cfb_open_exact] >>
  pop_assum SUBST1_TAC >> Cases_on `fc_infer (A::G) b` >> simp[fc_infer_def]
QED
