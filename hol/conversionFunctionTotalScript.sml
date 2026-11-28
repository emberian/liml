Theory conversionFunctionTotal
Ancestors
  conversionFunction list option

(* The predicate recurses on the function type, including its domain.
   A closure carries its lexical environment and promises to evaluate its
   actual body on every computable argument, even at higher type. *)
Definition fc_computes_def:
  (fc_computes FCScriptTy v ⇔ ∃p. v = FCCode p) ∧
  (fc_computes FCAddrTy v ⇔ ∃a. v = FCAddress a) ∧
  (fc_computes (FCArrow A B) v ⇔
    ∃body env. v = FCClosure A body env ∧
      ∀u. fc_computes A u ⇒
        ∃r. fc_eval (u::env) body r ∧ fc_computes B r)
End

Theorem fc_computable_lookup[local]:
  LIST_REL fc_computes G env ∧ oEL i G = SOME A ⇒
  ∃u. oEL i env = SOME u ∧ fc_computes A u
Proof
  rw[LIST_REL_EL_EQN,oEL_EQ_EL] >>
  metis_tac[]
QED

Theorem fc_computable_application[local]:
  fc_eval env f v ∧ fc_computes (FCArrow A B) v ∧
  fc_eval env a u ∧ fc_computes A u ⇒
  ∃r. fc_eval env (FCApp f a) r ∧ fc_computes B r
Proof
  rw[fc_computes_def] >> metis_tac[fc_eval_rules]
QED

(* An open well-typed term computes under every compatible valuation;
   the argument-passing clause reuses the environment captured by that
   particular closure, regardless of which caller supplies the argument. *)
Theorem fc_fundamental:
  ∀t G A env. fc_infer G t = SOME A ∧ LIST_REL fc_computes G env ⇒
    ∃v. fc_eval env t v ∧ fc_computes A v
Proof
  Induct
  >- (simp[fc_infer_def] >> metis_tac[fc_computable_lookup,fc_eval_rules])
  >- (rw[fc_infer_def,AllCaseEqs()] >> simp[fc_computes_def] >>
      metis_tac[fc_eval_rules,LIST_REL_def])
  >- (rw[fc_infer_def,AllCaseEqs()] >> metis_tac[fc_computable_application])
  >- (rw[fc_infer_def,fc_computes_def] >> metis_tac[fc_eval_rules])
  >- (rw[fc_infer_def,fc_computes_def] >> metis_tac[fc_eval_rules])
  >- (rw[fc_infer_def,AllCaseEqs(),fc_computes_def] >>
      metis_tac[fc_computes_def,fc_eval_rules])
  >- (rw[fc_infer_def,AllCaseEqs(),fc_computes_def] >>
      metis_tac[fc_computes_def,fc_eval_rules])
  >> rw[fc_infer_def,AllCaseEqs(),fc_computes_def] >>
     metis_tac[fc_computes_def,fc_eval_rules]
QED

Theorem fc_closed_evaluates:
  fc_infer [] t = SOME A ⇒ ∃v. fc_eval [] t v ∧ fc_computes A v
Proof
  metis_tac[fc_fundamental,LIST_REL_def]
QED

Theorem fc_computable_closure:
  fc_infer (A::G) body = SOME B ∧ LIST_REL fc_computes G env ⇒
  fc_computes (FCArrow A B) (FCClosure A body env)
Proof
  simp[fc_computes_def] >> metis_tac[fc_fundamental,LIST_REL_def]
QED

Theorem fc_computable_apply:
  fc_computes (FCArrow A B) f ∧ fc_computes A x ⇒
    ∃v. fc_apply f x v ∧ fc_computes B v
Proof
  rw[fc_computes_def,fc_apply_def] >> metis_tac[]
QED
