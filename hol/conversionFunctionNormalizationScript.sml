Theory conversionFunctionNormalization
Ancestors
  conversionFunction conversionFunctionTotal conversionFunctionExecution
  conversionFunctionValue list option arithmetic

(* Admission inspects all lexical values recursively. Turn that concrete
   check on an imported closure into the logical relation at its arrow
   type, including higher-order arguments and captured closures. *)
Theorem fc_received_computes:
  (∀(v : 'a fc_value) A. fc_value_type v = SOME A ⇒ fc_computes A v) ∧
  (∀(env : 'a fc_value list) G. fc_value_types env = SOME G ⇒ LIST_REL fc_computes G env)
Proof
  ho_match_mp_tac fc_value_induction >> rpt conj_tac
  >- simp[fc_value_type_def,fc_computes_def]
  >- simp[fc_value_type_def,fc_computes_def]
  >- (rw[fc_received_closure] >> metis_tac[fc_computable_closure])
  >- simp[fc_value_type_def]
  >> rw[fc_value_type_def,AllCaseEqs()] >> simp[]
QED

(* This budget is administrative elaboration height. Source and run-time
   operation budgets are separate; successful normalization produces the
   actual stage value, with every script address and branch retained. *)
Theorem fc_checked_eventually:
  fc_value_types env = SOME G ∧ fc_infer G t = SOME A ⇒
    ∃k v. fc_value_type v = SOME A ∧ fc_computes A v ∧
      ∀m. k ≤ m ⇒ fc_run m env t = SOME v
Proof
  strip_tac >>
  ‘LIST_REL fc_computes G env’ by metis_tac[fc_received_computes] >>
  ‘∃v. fc_eval env t v ∧ fc_computes A v’ by metis_tac[fc_fundamental] >>
  metis_tac[fc_value_preservation,fc_run_complete,fc_run_monotone]
QED

Theorem fc_script_normal_form:
  fc_value_types env = SOME G ∧ fc_infer G t = SOME FCScriptTy ⇒
   ∃!p. ∃k. fc_run k env t = SOME (FCCode p)
Proof
  strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- metis_tac[fc_checked_eventually,fc_computes_def,LESS_EQ_REFL]
  >> metis_tac[fc_eval_fuel,fc_eval_deterministic,fc_value_11]
QED

Theorem fc_closed_total:
  fc_infer [] t = SOME A ⇒
    ∃fuel v. fc_run fuel [] t = SOME v ∧ fc_computes A v
Proof
  metis_tac[fc_closed_evaluates,fc_eval_fuel]
QED

Theorem fc_closed_script_total:
  fc_infer [] t = SOME FCScriptTy ⇒
    ∃fuel p. fc_run fuel [] t = SOME (FCCode p)
Proof
  metis_tac[fc_closed_total,fc_computes_def]
QED

Triviality fcn_apply_frame:
  fc_eval [f;x] (FCApp (FCVar 0) (FCVar 1)) v ⇔ fc_apply f x v
Proof
  ‘∀i u. fc_eval [f;x] (FCVar i) u ⇔ oEL i [f;x] = SOME u’
    by (rpt gen_tac >> once_rewrite_tac[fc_eval_cases] >> simp[]) >>
  simp[fc_eval_application,fc_apply_def,oEL_def]
QED

Theorem fc_received_application_total:
  fc_value_type f = SOME (FCArrow A B) ∧ fc_value_type x = SOME A ⇒
    ∃k v. fc_apply f x v ∧ fc_value_type v = SOME B ∧
      ∀m. k ≤ m ⇒ fc_run m [f;x] (FCApp (FCVar 0) (FCVar 1)) = SOME v
Proof
  strip_tac >>
  ‘fc_value_types [f;x] = SOME [FCArrow A B; A]’ by simp[fc_value_type_def] >>
  ‘fc_infer [FCArrow A B; A] (FCApp (FCVar 0) (FCVar 1)) = SOME B’
    by simp[fc_infer_def,oEL_def] >>
  drule_all fc_checked_eventually >> strip_tac >>
  qexistsl_tac [‘k’,‘v’] >> simp[] >>
  ‘fc_eval [f;x] (FCApp (FCVar 0) (FCVar 1)) v’
    by metis_tac[fc_eval_fuel,LESS_EQ_REFL] >>
  metis_tac[fcn_apply_frame]
QED
