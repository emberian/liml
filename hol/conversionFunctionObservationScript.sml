Theory conversionFunctionObservation
Ancestors
  conversionFunctionExtensional conversionFunctionExecution conversionFunction conversionFunctionLinkSyntax list option

(* Term comparison uses the same higher-order observation as the typed
   eta law. Source and target bodies may have different syntax and captures. *)
Definition cfb_obs_def:
  cfb_obs ty v w <=> fce_rel ty v w
End

Definition cfb_terms_def:
  cfb_terms ty e t d u <=>
    ?v w. fc_eval e t v /\ fc_eval d u w /\ cfb_obs ty v w
End

Theorem cfb_apply_deterministic:
  fc_apply f x u /\ fc_apply f x v ==> u = v
Proof
  rw[fc_apply_def] >> gvs[] >> metis_tac[fc_eval_deterministic]
QED

Theorem cfb_obs_sym:
  !ty x y. cfb_obs ty x y ==> cfb_obs ty y x
Proof
  simp[cfb_obs_def] >> Induct >> rw[fce_rel_def] >> metis_tac[]
QED

Theorem cfb_obs_trans:
  !ty x y z. cfb_obs ty x y /\ cfb_obs ty y z ==> cfb_obs ty x z
Proof
  simp[cfb_obs_def] >> Induct >> rw[fce_rel_def] >>
  metis_tac[cfb_obs_sym,cfb_obs_def,cfb_apply_deterministic]
QED

Theorem cfb_terms_sym:
  cfb_terms ty e t d u ==> cfb_terms ty d u e t
Proof
  rw[cfb_terms_def] >> metis_tac[cfb_obs_sym]
QED

Theorem cfb_terms_trans:
  cfb_terms ty e t d u /\ cfb_terms ty d u k s ==> cfb_terms ty e t k s
Proof
  rw[cfb_terms_def] >> metis_tac[fc_eval_deterministic,cfb_obs_trans]
QED

Theorem cfb_terms_script_observation:
  cfb_terms FCScriptTy e t d u <=>
  ?p. fc_eval e t (FCCode p) /\ fc_eval d u (FCCode p)
Proof simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[]
QED

Theorem cfb_terms_address_observation:
  cfb_terms FCAddrTy e t d u <=>
  ?r. fc_eval e t (FCAddress r) /\ fc_eval d u (FCAddress r)
Proof simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[]
QED

Theorem cfb_terms_var:
  oEL i e = SOME v /\ oEL j d = SOME w /\ cfb_obs A v w ==>
  cfb_terms A e (FCVar i) d (FCVar j)
Proof
  rw[cfb_terms_def] >> metis_tac[el 1 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfb_terms_lam_iff:
  cfb_terms (FCArrow A B) e (FCLam A t) d (FCLam A u) <=>
  !x y. cfb_obs A x y ==> cfb_terms B (x::e) t (y::d) u
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def,fce_eval_lam,fc_apply_def]
QED

Theorem cfb_terms_lam:
  (!x y. cfb_obs A x y ==> cfb_terms B (x::e) t (y::d) u) ==>
  cfb_terms (FCArrow A B) e (FCLam A t) d (FCLam A u)
Proof simp[cfb_terms_lam_iff]
QED

Theorem cfb_terms_app:
  cfb_terms (FCArrow A B) e f d g /\ cfb_terms A e t d u ==>
  cfb_terms B e (FCApp f t) d (FCApp g u)
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def,fc_apply_def,fc_eval_application] >>
  metis_tac[]
QED

Theorem cfb_terms_script:
  cfb_terms FCScriptTy e (FCScript t) d (FCScript t)
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[el 4 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfb_terms_addr:
  cfb_terms FCAddrTy e (FCAddr r) d (FCAddr r)
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[el 5 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfb_terms_do:
  cfb_terms FCAddrTy e t d u ==> cfb_terms FCScriptTy e (FCDo t op) d (FCDo u op)
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[el 6 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfb_terms_seq:
  cfb_terms FCScriptTy e s d u /\ cfb_terms FCScriptTy e t d v ==>
  cfb_terms FCScriptTy e (FCSeq s t) d (FCSeq u v)
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[el 7 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfb_terms_if:
  cfb_terms FCAddrTy e r d r' /\ cfb_terms FCScriptTy e s d s' /\
  cfb_terms FCScriptTy e t d t' ==>
  cfb_terms FCScriptTy e (FCIf r i w s t) d (FCIf r' i w s' t')
Proof
  simp[cfb_terms_def,cfb_obs_def,fce_rel_def] >> metis_tac[el 8 (CONJUNCTS fc_eval_rules)]
QED
