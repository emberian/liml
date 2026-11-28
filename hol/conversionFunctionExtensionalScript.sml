Theory conversionFunctionExtensional
Ancestors
  conversionFunction conversionFunctionLinkSyntax list option pair

(* A script observation includes its complete instructions and cut references.
   At function type the observer can supply related arguments, then continue
   observing the two results at their (possibly higher) common type. *)
Definition fce_rel_def:
  (fce_rel FCScriptTy x y ⇔ ∃p. x = FCCode p ∧ y = FCCode p) ∧
  (fce_rel FCAddrTy x y ⇔ ∃r. x = FCAddress r ∧ y = FCAddress r) ∧
  (fce_rel (FCArrow A B) f g ⇔
    (∃b e. f = FCClosure A b e) ∧ (∃b e. g = FCClosure A b e) ∧
    ∀x y. fce_rel A x y ⇒
      ∃u v. fc_apply f x u ∧ fc_apply g y v ∧ fce_rel B u v)
End

(* Only variables in the typing context may be observed by the term. *)
Definition fce_env_def:
  fce_env G l r ⇔ ∀i A. oEL i G = SOME A ⇒
    ∃x y. oEL i l = SOME x ∧ oEL i r = SOME y ∧ fce_rel A x y
End

Theorem fce_env_empty[simp]:
  fce_env [] l r
Proof simp[fce_env_def,oEL_def]
QED

Theorem fce_env_cons:
  fce_rel A x y ∧ fce_env G l r ⇒ fce_env (A::G) (x::l) (y::r)
Proof
  simp[fce_env_def] >> strip_tac >> Cases >> simp[oEL_def] >> metis_tac[]
QED

Theorem fce_eval_var[simp]:
  fc_eval e (FCVar i) v ⇔ oEL i e = SOME v
Proof once_rewrite_tac[fc_eval_cases] >> simp[]
QED

Theorem fce_eval_lam[simp]:
  fc_eval e (FCLam A b) v ⇔ v = FCClosure A b e
Proof once_rewrite_tac[fc_eval_cases] >> simp[] >> metis_tac[]
QED

(* The eta wrapper closes over a value already produced by the sender;
   evaluating the wrapper never runs a script carried in that value. *)
Definition fce_eta_def:
  fce_eta A f = FCClosure A (FCApp (FCVar 1) (FCVar 0)) [f]
End

Theorem fce_eta_application[simp]:
  fc_apply (fce_eta A f) x v ⇔ fc_apply f x v
Proof
  simp[fce_eta_def,fc_apply_def,fc_eval_application,oEL_def] >>
  metis_tac[]
QED

Theorem fce_eta_left[simp]:
  fce_rel (FCArrow A B) f g ⇒ fce_rel (FCArrow A B) (fce_eta A f) g
Proof simp[fce_rel_def] >>
  metis_tac[fce_eta_def]
QED

Theorem fce_eta_right[simp]:
  fce_rel (FCArrow A B) f g ⇒ fce_rel (FCArrow A B) f (fce_eta A g)
Proof simp[fce_rel_def] >> metis_tac[fce_eta_def]
QED

Triviality fce_related_application:
  fc_eval l f a ∧ fc_eval r f b ∧ fce_rel (FCArrow A B) a b ∧
  fc_eval l t x ∧ fc_eval r t y ∧ fce_rel A x y ⇒
  ∃u v. fc_eval l (FCApp f t) u ∧ fc_eval r (FCApp f t) v ∧ fce_rel B u v
Proof
  simp[fce_rel_def,fc_apply_def,fc_eval_application] >> metis_tac[]
QED

Triviality fce_related_lambda:
  (∀x y. fce_rel A x y ⇒ ∃u v. fc_eval (x::l) b u ∧ fc_eval (y::r) b v ∧ fce_rel B u v) ⇒
  fce_rel (FCArrow A B) (FCClosure A b l) (FCClosure A b r)
Proof simp[fce_rel_def,fc_apply_def]
QED

Triviality fce_related_seq:
  (∃u v. fc_eval l p u ∧ fc_eval r p v ∧ fce_rel FCScriptTy u v) ∧
  (∃u v. fc_eval l q u ∧ fc_eval r q v ∧ fce_rel FCScriptTy u v) ⇒
  ∃u v. fc_eval l (FCSeq p q) u ∧ fc_eval r (FCSeq p q) v ∧ fce_rel FCScriptTy u v
Proof
  rw[fce_rel_def] >> gvs[] >> metis_tac[el 7 (CONJUNCTS fc_eval_rules)]
QED

Triviality fce_related_if:
  (∃u v. fc_eval l addr u ∧ fc_eval r addr v ∧ fce_rel FCAddrTy u v) ∧
  (∃u v. fc_eval l p u ∧ fc_eval r p v ∧ fce_rel FCScriptTy u v) ∧
  (∃u v. fc_eval l q u ∧ fc_eval r q v ∧ fce_rel FCScriptTy u v) ⇒
  ∃u v. fc_eval l (FCIf addr ix w p q) u ∧ fc_eval r (FCIf addr ix w p q) v ∧ fce_rel FCScriptTy u v
Proof
  rw[fce_rel_def] >> gvs[] >> metis_tac[el 8 (CONJUNCTS fc_eval_rules)]
QED

Theorem fce_fundamental:
  ∀t G A l r. fc_infer G t = SOME A ∧ fce_env G l r ⇒
    ∃u v. fc_eval l t u ∧ fc_eval r t v ∧ fce_rel A u v
Proof
  Induct
  >- (simp[fc_infer_def,fce_env_def] >> metis_tac[])
  >- (rw[fc_infer_def,AllCaseEqs()] >> simp[] >>
      metis_tac[fce_env_cons,fce_related_lambda])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[fce_related_application])
  >- (rw[fc_infer_def,fce_rel_def] >> metis_tac[fc_eval_rules])
  >- (rw[fc_infer_def,fce_rel_def] >> metis_tac[fc_eval_rules])
  >- (rw[fc_infer_def,AllCaseEqs(),fce_rel_def] >>
      metis_tac[fce_rel_def,el 6 (CONJUNCTS fc_eval_rules)])
  >- (rw[fc_infer_def,AllCaseEqs()] >> irule fce_related_seq >> metis_tac[])
  >> rw[fc_infer_def,AllCaseEqs()] >> irule fce_related_if >> metis_tac[]
QED

(* An arbitrary typed source observer, including one that stores or
   applies a higher-order function repeatedly, emits the very same script.
   Any binding of captures or clock interpreter consequently sees the same
   script at that cut. *)
Theorem fce_script_observer:
  fc_infer (A::G) observer = SOME FCScriptTy ∧ fce_rel A f g ∧ fce_env G l r ⇒
  ∃p. fc_eval (f::l) observer (FCCode p) ∧ fc_eval (g::r) observer (FCCode p)
Proof
  strip_tac >>
  qspecl_then [`observer`,`A::G`,`FCScriptTy`,`f::l`,`g::r`] mp_tac fce_fundamental >>
  simp[fce_env_cons,fce_rel_def] >> metis_tac[]
QED

Theorem fce_rel_symmetric:
  ∀A x y. fce_rel A x y ⇒ fce_rel A y x
Proof
  Induct >> simp[fce_rel_def] >> metis_tac[]
QED
