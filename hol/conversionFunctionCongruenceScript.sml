Theory conversionFunctionCongruence
Ancestors
  conversionFunctionBeta conversionFunctionObservation conversionFunctionSubstitution
  conversionFunctionExtensional conversionFunctionExecution conversionFunction list option

(* The conversion judgment is indexed by both the variable telescope and
   the result type. Both sides of each constructor can change at once. *)
Inductive cfc_beta:
  (∀G A t. fc_infer G t = SOME A ⇒ cfc_beta G A t t) ∧
  (∀G A t u. cfc_beta G A t u ⇒ cfc_beta G A u t) ∧
  (∀G A t m u. cfc_beta G A t m ∧ cfc_beta G A m u ⇒ cfc_beta G A t u) ∧
  (∀G A B b x. fc_infer (A::G) b = SOME B ∧ fc_infer G x = SOME A ⇒
    cfc_beta G B (FCApp (FCLam A b) x) (cfb_open x b)) ∧
  (∀G A B b d. cfc_beta (A::G) B b d ⇒
    cfc_beta G (FCArrow A B) (FCLam A b) (FCLam A d)) ∧
  (∀G A B f g x y. cfc_beta G (FCArrow A B) f g ∧ cfc_beta G A x y ⇒
    cfc_beta G B (FCApp f x) (FCApp g y)) ∧
  (∀G r s op. cfc_beta G FCAddrTy r s ⇒
    cfc_beta G FCScriptTy (FCDo r op) (FCDo s op)) ∧
  (∀G p q p' q'. cfc_beta G FCScriptTy p p' ∧ cfc_beta G FCScriptTy q q' ⇒
    cfc_beta G FCScriptTy (FCSeq p q) (FCSeq p' q')) ∧
  (∀G r r' i w p p' q q'. cfc_beta G FCAddrTy r r' ∧
    cfc_beta G FCScriptTy p p' ∧ cfc_beta G FCScriptTy q q' ⇒
    cfc_beta G FCScriptTy (FCIf r i w p q) (FCIf r' i w p' q'))
End

Theorem cfc_beta_typed:
  ∀G A t u. cfc_beta G A t u ⇒ fc_infer G t = SOME A ∧ fc_infer G u = SOME A
Proof
  ho_match_mp_tac cfc_beta_ind >> rw[fc_infer_def] >> metis_tac[cfb_open_typed]
QED

Theorem cfc_beta_substitution:
  ∀G A t u. cfc_beta G A t u ⇒
    ∀D s. cfb_subok G D s ⇒ cfc_beta D A (cfb_sub s t) (cfb_sub s u)
Proof
  ho_match_mp_tac cfc_beta_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> simp[cfb_open_naturality] >>
  metis_tac[cfb_substitution,cfb_subok_lift,cfc_beta_rules]
QED

(* The argument as well as the open body can be replaced by a convertible
   term, even when the body duplicates or discards the binder. *)
Theorem cfc_beta_open_congruence:
  cfc_beta (A::G) B b d ∧ cfc_beta G A x y ⇒
    cfc_beta G B (cfb_open x b) (cfb_open y d)
Proof
  strip_tac >>
  `cfc_beta G B (FCApp (FCLam A b) x) (FCApp (FCLam A d) y)`
    by metis_tac[el 5 (CONJUNCTS cfc_beta_rules),el 6 (CONJUNCTS cfc_beta_rules)] >>
  `cfc_beta G B (FCApp (FCLam A b) x) (cfb_open x b) ∧
   cfc_beta G B (FCApp (FCLam A d) y) (cfb_open y d)`
    by metis_tac[cfc_beta_typed,el 4 (CONJUNCTS cfc_beta_rules)] >>
  metis_tac[el 2 (CONJUNCTS cfc_beta_rules),el 3 (CONJUNCTS cfc_beta_rules)]
QED

Triviality cfc_env_sym:
  fce_env G l r ⇒ fce_env G r l
Proof simp[fce_env_def] >> metis_tac[fce_rel_symmetric]
QED

Triviality cfc_env_right:
  fce_env G l r ⇒ fce_env G r r
Proof simp[fce_env_def] >> metis_tac[cfb_obs_sym,cfb_obs_trans,cfb_obs_def]
QED

Theorem cfc_beta_sound:
  ∀G A t u. cfc_beta G A t u ⇒ ∀l r. fce_env G l r ⇒ cfb_terms A l t r u
Proof
  ho_match_mp_tac cfc_beta_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac
  >- metis_tac[fce_fundamental,cfb_terms_def,cfb_obs_def]
  >- metis_tac[cfc_env_sym,cfb_terms_sym]
  >- metis_tac[cfc_env_right,cfb_terms_trans]
  >- metis_tac[cfb_beta_open]
  >- (irule cfb_terms_lam >> metis_tac[fce_env_cons,cfb_obs_def])
  >- metis_tac[cfb_terms_app]
  >- metis_tac[cfb_terms_do]
  >- metis_tac[cfb_terms_seq]
  >> metis_tac[cfb_terms_if]
QED

(* An observer can use its argument as often as it likes, including at
   function type. Its script has identical branch data and cut addresses. *)
Theorem cfc_beta_observer:
  cfc_beta G A t u ∧ fc_infer (A::G) observer = SOME FCScriptTy ∧ fce_env G l r ⇒
  ∃x y p. fc_eval l t x ∧ fc_eval r u y ∧
          fc_eval (x::l) observer (FCCode p) ∧ fc_eval (y::r) observer (FCCode p)
Proof
  metis_tac[cfc_beta_sound,cfb_terms_def,cfb_obs_def,fce_script_observer]
QED

Theorem cfc_beta_script:
  cfc_beta G FCScriptTy t u ∧ fce_env G l r ⇒
  (fc_eval l t (FCCode p) ⇔ fc_eval r u (FCCode p))
Proof
  strip_tac >> drule_all cfc_beta_sound >>
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[fc_eval_deterministic]
QED
