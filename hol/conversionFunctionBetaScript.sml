Theory conversionFunctionBeta
Ancestors
  conversionFunctionObservation conversionFunctionSubstitution
  conversionFunctionExtensional conversionFunctionExecution conversionFunction
  list option arithmetic

(* The two sides can have different layouts and concrete closure records. *)
Definition cfb_ren_env_def:
  cfb_ren_env G l f r ⇔
    ∀i A. oEL i G = SOME A ⇒
      ∃x y. oEL i l = SOME x ∧ oEL (f i) r = SOME y ∧ cfb_obs A x y
End

Theorem cfb_ren_env_cons[local]:
  cfb_ren_env G l f r ∧ cfb_obs A x y ⇒
  cfb_ren_env (A::G) (x::l) (cfb_up f) (y::r)
Proof
  rw[cfb_ren_env_def] >> Cases_on `i` >> gvs[oEL_def] >> metis_tac[]
QED

Theorem cfb_renaming_meaning:
  ∀t G A l r f. fc_infer G t = SOME A ∧ cfb_ren_env G l f r ⇒
    cfb_terms A l t r (cfb_ren f t)
Proof
  Induct
  >- (simp[fc_infer_def,cfb_ren_env_def] >> metis_tac[cfb_terms_var])
  >- (rw[fc_infer_def,AllCaseEqs()] >> irule cfb_terms_lam >>
      metis_tac[cfb_ren_env_cons])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_app])
  >- simp[fc_infer_def,cfb_terms_script]
  >- simp[fc_infer_def,cfb_terms_addr]
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_do])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_seq])
  >> rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_if]
QED

Theorem cfb_semantic_weakening:
  fc_infer D t = SOME A ∧ fce_env D d d ⇒
  cfb_terms A d t (w::d) (cfb_ren SUC t)
Proof
  strip_tac >> irule cfb_renaming_meaning >> qexists_tac `D` >>
  fs[cfb_ren_env_def,fce_env_def,cfb_obs_def,oEL_def]
QED

Definition cfb_sub_env_def:
  cfb_sub_env G l s r ⇔ ∀i A. oEL i G = SOME A ⇒ cfb_terms A l (FCVar i) r (s i)
End

Triviality cfb_succ_left:
  cfb_terms B (u::l) (FCVar (SUC n)) r b ⇔ cfb_terms B l (FCVar n) r b
Proof simp[cfb_terms_def,oEL_def]
QED

Triviality cfb_sub_env_cons:
  cfb_subok G D s ∧ cfb_sub_env G l s r ∧ fce_env D r r ∧ cfb_obs A x y ⇒
  cfb_sub_env (A::G) (x::l) (cfb_lift s) (y::r)
Proof
  simp[cfb_sub_env_def,cfb_subok_def] >> rpt strip_tac >> Cases_on `i` >>
  gvs[oEL_def,cfb_succ_left]
  >- (irule cfb_terms_var >> simp[oEL_def])
  >> metis_tac[cfb_semantic_weakening,cfb_terms_trans]
QED

Triviality cfb_self_right:
  cfb_obs A x y ⇒ fce_rel A y y
Proof metis_tac[cfb_obs_def,cfb_obs_sym,cfb_obs_trans]
QED

Triviality cfb_right_cons:
  fce_env D r r ∧ cfb_obs A x y ⇒ fce_env (A::D) (y::r) (y::r)
Proof
  metis_tac[fce_env_cons,cfb_self_right]
QED

(* Simultaneous, capture-avoiding substitution commutes with observation,
   including when an argument is a suspended function of higher type. *)
Theorem cfb_substitution_meaning:
  ∀t G D A l r s. fc_infer G t = SOME A ∧ cfb_subok G D s ∧
      cfb_sub_env G l s r ∧ fce_env D r r ⇒ cfb_terms A l t r (cfb_sub s t)
Proof
  Induct
  >- (simp[fc_infer_def,cfb_sub_env_def] >> metis_tac[])
  >- (rw[fc_infer_def,AllCaseEqs()] >> irule cfb_terms_lam >>
      metis_tac[cfb_subok_lift,cfb_sub_env_cons,cfb_right_cons])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_app])
  >- simp[fc_infer_def,cfb_terms_script]
  >- simp[fc_infer_def,cfb_terms_addr]
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_do])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_seq])
  >> rw[fc_infer_def,AllCaseEqs()] >> metis_tac[cfb_terms_if]
QED

Triviality cfb_sub_one:
  fc_infer G t = SOME A ⇒ cfb_subok (A::G) G (cfb_one t)
Proof
  rw[cfb_subok_def] >> Cases_on `i` >> gvs[oEL_def,fc_infer_def]
QED

Triviality cfb_eval_one:
  fce_env G l r ∧ fc_eval r t y ∧ cfb_obs A x y ⇒
  cfb_sub_env (A::G) (x::l) (cfb_one t) r
Proof
  rw[cfb_sub_env_def] >> Cases_on `i` >> gvs[oEL_def,cfb_succ_left]
  >- (simp[cfb_terms_def,oEL_def] >> metis_tac[])
  >> fs[fce_env_def] >> metis_tac[cfb_obs_def,cfb_terms_var]
QED

Triviality cfb_env_right:
  fce_env G l r ⇒ fce_env G r r
Proof
  simp[fce_env_def] >> metis_tac[cfb_obs_def,cfb_self_right]
QED

Theorem cfb_beta_open:
  fc_infer G t = SOME A ∧ fc_infer (A::G) b = SOME B ∧ fce_env G l r ⇒
  cfb_terms B l (FCApp (FCLam A b) t) r (cfb_open t b)
Proof
  strip_tac >>
  `∃u v. fc_eval l t u ∧ fc_eval r t v ∧ cfb_obs A u v`
    by metis_tac[fce_fundamental,cfb_obs_def] >>
  `cfb_sub_env (A::G) (u::l) (cfb_one t) r`
    by metis_tac[cfb_eval_one,cfb_obs_def] >>
  `cfb_terms B (u::l) b r (cfb_open t b)`
    by metis_tac[cfb_open_def,cfb_substitution_meaning,cfb_sub_one,cfb_env_right] >>
  fs[cfb_terms_def,fc_eval_beta] >> metis_tac[]
QED

Theorem cfb_beta_script:
  fc_infer G t = SOME A ∧ fc_infer (A::G) b = SOME FCScriptTy ∧ fce_env G l r ⇒
  (fc_eval l (FCApp (FCLam A b) t) (FCCode p) ⇔
   fc_eval r (cfb_open t b) (FCCode p))
Proof
  strip_tac >> drule_all cfb_beta_open >>
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[fc_eval_deterministic]
QED

(* The consumer can capture the argument, apply it repeatedly or return another
   function. Ground observation retains every instruction and cut address. *)
Theorem cfb_beta_consumer:
  fc_infer G t = SOME A ∧ fc_infer (A::G) b = SOME B ∧
  fc_infer (B::G) consumer = SOME ty ∧ fce_env G l r ⇒
  cfb_terms ty l (FCApp (FCLam B consumer) (FCApp (FCLam A b) t))
              r (FCApp (FCLam B consumer) (cfb_open t b))
Proof
  strip_tac >>
  `fc_infer G (FCLam B consumer) = SOME (FCArrow B ty)` by simp[fc_infer_def] >>
  `cfb_terms (FCArrow B ty) l (FCLam B consumer) r (FCLam B consumer)`
    by metis_tac[cfb_terms_def,cfb_obs_def,fce_fundamental] >>
  metis_tac[cfb_terms_app,cfb_beta_open]
QED

Theorem cfb_beta_consumer_script:
  fc_infer G t = SOME A ∧ fc_infer (A::G) b = SOME B ∧
  fc_infer (B::G) consumer = SOME FCScriptTy ∧ fce_env G l r ⇒
  (fc_eval l (FCApp (FCLam B consumer) (FCApp (FCLam A b) t)) (FCCode p) ⇔
   fc_eval r (FCApp (FCLam B consumer) (cfb_open t b)) (FCCode p))
Proof
  strip_tac >> drule_all cfb_beta_consumer >>
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[fc_eval_deterministic]
QED
