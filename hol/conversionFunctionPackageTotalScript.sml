Theory conversionFunctionPackageTotal
Ancestors
  conversionFunctionPackageTyping conversionFunctionPackage conversionFunctionValue
  conversionFunctionNormalization conversionFunctionExecution conversionFunction list option pair

Theorem fcp_value_type_map:
  (!v:'a fc_value. fc_value_type (fcp_mapval f v) = fc_value_type v) /\
  (!vs:'a fc_value list. fc_value_types (fcp_env f vs) = fc_value_types vs)
Proof
  ho_match_mp_tac fc_value_induction >>
  simp[fcp_mapval_def,fc_value_type_def,fcp_infer]
QED

Definition fcp_well_def:
  fcp_well (pool,v) A <=> fcp_value_ok (LENGTH pool) v /\ fc_value_type v = SOME A
End

Definition fcp_run_def:
  fcp_run k (fp,fn) (xp,arg) =
    OPTION_MAP (λv. (fp ++ xp,v))
      (fc_run k [fn;fcp_mapval ($+ (LENGTH fp)) arg] (FCApp (FCVar 0) (FCVar 1)))
End

Triviality fcp_application_frame:
  fc_eval [f;x] (FCApp (FCVar 0) (FCVar 1)) v ⇔ fc_apply f x v
Proof
  ‘∀i u. fc_eval [f;x] (FCVar i) u ⇔ oEL i [f;x] = SOME u’
    by (rpt gen_tac >> once_rewrite_tac[fc_eval_cases] >> simp[]) >>
  simp[fc_eval_application,fc_apply_def,oEL_def]
QED

Theorem fcp_run_matches:
  (?k. fcp_run k (fp,fn) (xp,arg) = SOME (pool,v)) <=>
  fcp_apply (fp,fn) (xp,arg) (pool,v)
Proof
  simp[fcp_run_def,OPTION_MAP_EQ_SOME,fcp_apply_def, PULL_EXISTS] >>
  metis_tac[fc_eval_fuel,fcp_application_frame]
QED

(* An imported function, its captured arguments and the independently authored
   argument are checked at their own pool boundaries. Both the concrete result
   type and every lexical slot of the returned higher-order value are admitted. *)
Theorem fcp_received_total:
  fcp_well (fp,fn) (FCArrow A B) /\ fcp_well (xp,arg) A ==>
  ?k v. fcp_apply (fp,fn) (xp,arg) (fp ++ xp,v) /\
        fcp_well (fp ++ xp,v) B /\
        !j. k <= j ==> fcp_run j (fp,fn) (xp,arg) = SOME (fp ++ xp,v)
Proof
  simp[fcp_well_def] >> strip_tac >>
  `fc_value_type (fcp_mapval ($+ (LENGTH fp)) arg) = SOME A`
     by simp[fcp_value_type_map] >>
  ‘∃k v. fc_apply fn (fcp_mapval ($+ (LENGTH fp)) arg) v ∧ fc_value_type v = SOME B ∧
     ∀m. k ≤ m ⇒ fc_run m [fn;fcp_mapval ($+ (LENGTH fp)) arg]
        (FCApp (FCVar 0) (FCVar 1)) = SOME v’ by metis_tac[fc_received_application_total] >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`k`,`v`] >> simp[fcp_run_def,fcp_apply_def] >>
  metis_tac[fcp_apply_scoped,fcp_apply_def,LENGTH_APPEND]
QED

Theorem fcp_received_unique:
  fcp_apply (fp,fn) (xp,x) (pool,v) /\
  fcp_apply (fp,fn) (xp,x) (pool',v') ==> pool = pool' /\ v = v'
Proof
  simp[fcp_apply_def,fc_apply_def] >> rw[] >> gvs[] >>
  metis_tac[fc_eval_deterministic]
QED
