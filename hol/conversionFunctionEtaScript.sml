Theory conversionFunctionEta
Ancestors
  conversionFunctionBeta conversionFunctionObservation conversionFunctionSubstitution
  conversionFunctionExtensionalClock conversionFunctionExtensional conversionFunctionExecution
  conversionFunction conversionFunctionValue list option

Definition fce_eta_term_def:
  fce_eta_term A t = FCLam A (FCApp (cfb_ren SUC t) (FCVar 0))
End

Theorem fce_eta_term_typed:
  fc_infer G t = SOME (FCArrow A B) ⇒
  fc_infer G (fce_eta_term A t) = SOME (FCArrow A B)
Proof simp[fce_eta_term_def,fc_infer_def,oEL_def,cfb_weaken_exact]
QED

Triviality cfb_eta_body:
  fc_eval (x::r) g h ∧ fc_apply h x v ⇒
  fc_eval (x::r) (FCApp g (FCVar 0)) v
Proof simp[fc_eval_application,fc_apply_def,oEL_def] >> metis_tac[]
QED

Triviality cfb_eta_closure:
  cfb_obs (FCArrow A B) f g ∧
  (∀y. ∃h. fc_eval (y::r) body h ∧ cfb_obs (FCArrow A B) f h) ⇒
  cfb_obs (FCArrow A B) f (FCClosure A (FCApp body (FCVar 0)) r)
Proof
  simp[cfb_obs_def,fce_rel_def] >> rpt strip_tac >>
  gvs[fc_apply_def] >> metis_tac[cfb_eta_body,fc_apply_def]
QED

Theorem fce_eta_term_right:
  fc_infer G t = SOME (FCArrow A B) ∧ fce_env G r r ∧
  cfb_terms (FCArrow A B) l s r t ⇒
  cfb_terms (FCArrow A B) l s r (fce_eta_term A t)
Proof
  rw[cfb_terms_def,fce_eta_term_def] >>
  qexists_tac `v` >> simp[] >>
  irule cfb_eta_closure >> reverse conj_tac >- metis_tac[] >>
  gen_tac >>
  `cfb_terms (FCArrow A B) r t (y::r) (cfb_ren SUC t)`
    by metis_tac[cfb_semantic_weakening] >>
  fs[cfb_terms_def] >> metis_tac[cfb_obs_trans,fc_eval_deterministic]
QED

Theorem fce_eta_open:
  fc_infer G t = SOME (FCArrow A B) ∧ fce_env G l r ⇒
  cfb_terms (FCArrow A B) l t r (fce_eta_term A t)
Proof
  strip_tac >>
  `fce_env G r r` by
    (fs[fce_env_def] >> metis_tac[cfb_obs_def,cfb_obs_sym,cfb_obs_trans]) >>
  metis_tac[fce_fundamental,cfb_terms_def,cfb_obs_def,fce_eta_term_right]
QED

Theorem fce_eta_term_observer:
  fc_infer G t = SOME (FCArrow A B) ∧ fce_env G l r ∧
  fc_infer ((FCArrow A B)::D) consumer = SOME FCScriptTy ∧ fce_env D lex lex' ⇒
  ∃f g. fc_eval l t f ∧ fc_eval r (fce_eta_term A t) g ∧
    ∀rd act pool st out.
      (fce_observes (f::lex) consumer rd act pool st out ⇔
       fce_observes (g::lex') consumer rd act pool st out)
Proof
  strip_tac >> drule_all fce_eta_open >>
  simp[cfb_terms_def,cfb_obs_def] >> strip_tac >>
  qexistsl_tac [`v`,`w`] >> simp[] >> rpt gen_tac >>
  irule fce_observer_clock >> metis_tac[]
QED
