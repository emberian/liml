Theory conversionFunctionPayload
Ancestors
  conversionFunctionPackageTotal conversionFunctionPackageTyping conversionFunctionPackage
  conversionFunctionValue conversionFunctionExecution conversionScriptMap
  conversionFunctionLink conversionFunctionLinkSyntax
  conversionFunction list option pair combin

(* Mapping an action changes its representation at every literal occurrence,
   including scripts and closure bodies inside captured environments. Variable
   indices, lexical slots and relative phases retain their meanings. *)
Definition fcm_tree_def:
  fcm_tree g CFStop = CFStop /\
  fcm_tree g (CFNext r op t) = CFNext r (g op) (fcm_tree g t) /\
  fcm_tree g (CFCase r i v t e) = CFCase r i v (fcm_tree g t) (fcm_tree g e)
End

Definition fcm_term_def:
  fcm_term g (FCVar i) = FCVar i /\
  fcm_term g (FCLam A b) = FCLam A (fcm_term g b) /\
  fcm_term g (FCApp f x) = FCApp (fcm_term g f) (fcm_term g x) /\
  fcm_term g (FCScript p) = FCScript (fcm_tree g p) /\
  fcm_term g (FCAddr r) = FCAddr r /\
  fcm_term g (FCDo r op) = FCDo (fcm_term g r) (g op) /\
  fcm_term g (FCSeq p q) = FCSeq (fcm_term g p) (fcm_term g q) /\
  fcm_term g (FCIf r i v t e) =
    FCIf (fcm_term g r) i v (fcm_term g t) (fcm_term g e)
End

Definition fcm_value_def:
  fcm_value g (FCCode t) = FCCode (fcm_tree g t) /\
  fcm_value g (FCAddress r) = FCAddress r /\
  fcm_value g (FCClosure A b env) = FCClosure A (fcm_term g b) (fcm_env g env) /\
  fcm_env g [] = [] /\
  fcm_env g (v::vs) = fcm_value g v :: fcm_env g vs
End

Theorem fcm_env_map:
  !env. fcm_env g env = MAP (fcm_value g) env
Proof Induct >> simp[fcm_value_def]
QED

Theorem fcm_tree_join:
  !p q. fcm_tree g (cf_join p q) = cf_join (fcm_tree g p) (fcm_tree g q)
Proof Induct >> simp[fcm_tree_def,cf_join_def]
QED

Theorem fcm_commute_tree:
  !p. fcm_tree g (cfl_map f p) = cfl_map f (fcm_tree g p)
Proof Induct >> simp[fcm_tree_def,cfl_map_def]
QED

Theorem fcm_commute_term:
  !t. fcm_term g (fcp_term f t) = fcp_term f (fcm_term g t)
Proof Induct >> simp[fcm_term_def,fcp_term_def,fcm_commute_tree]
QED

Theorem fcm_commute_value:
  (!v. fcm_value g (fcp_mapval f v) = fcp_mapval f (fcm_value g v)) /\
  (!env. fcm_env g (fcp_env f env) = fcp_env f (fcm_env g env))
Proof
  ho_match_mp_tac fc_value_induction >>
  simp[fcm_value_def,fcp_mapval_def,fcm_commute_tree,fcm_commute_term]
QED

Theorem fcm_link:
  !t n m. cfl_link n m (fcm_tree g t) = csm_program g (cfl_link n m t)
Proof Induct >> simp[fcm_tree_def,cfl_link_def]
QED

Theorem fcm_lookup_run:
  !env i. oEL i (fcm_env g env) = OPTION_MAP (fcm_value g) (oEL i env)
Proof Induct >> simp[oEL_def,fcm_value_def] >> rw[]
QED

Theorem fcm_run:
  !k env t. fc_run k (fcm_env g env) (fcm_term g t) =
            OPTION_MAP (fcm_value g) (fc_run k env t)
Proof
  Induct >- simp[fc_run_def] >> rpt gen_tac >> Cases_on `t` >>
  simp[fc_run_def,fcm_term_def,fcm_value_def,fcm_lookup_run,fcm_tree_def] >>
  rpt (CASE_TAC >> gvs[fcm_value_def,fcm_tree_def,fcm_tree_join]) >>
  metis_tac[fcm_value_def]
QED

Triviality fcm_run_application =
  SIMP_RULE (srw_ss()) [fcm_value_def,fcm_term_def]
    (Q.SPECL [`k`,`[fn;arg]`,`FCApp (FCVar 0) (FCVar 1)`] fcm_run);

Theorem fcm_package_run:
  fcp_run k (MAP frame fp,fcm_value g fn) (MAP frame xp,fcm_value g arg) =
  OPTION_MAP (λ(pool,v). (MAP frame pool,fcm_value g v))
    (fcp_run k (fp,fn) (xp,arg))
Proof
  simp[fcp_run_def,GSYM (CONJUNCT1 fcm_commute_value),fcm_run_application] >>
  Cases_on `fc_run k [fn; fcp_mapval ($+ (LENGTH fp)) arg] (FCApp (FCVar 0) (FCVar 1))` >>
  simp[]
QED

Theorem fcm_eval:
  !env t v. fc_eval env t v ==>
    fc_eval (fcm_env g env) (fcm_term g t) (fcm_value g v)
Proof simp[fc_eval_fuel,fcm_run,OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem fcm_apply_value:
  fc_apply fn arg v ==> fc_apply (fcm_value g fn) (fcm_value g arg) (fcm_value g v)
Proof
  rw[fc_apply_def] >> simp[fcm_value_def] >> drule fcm_eval >> simp[fcm_value_def]
QED

Theorem fcm_apply:
  fcp_apply (fp,f) (xp,x) (pool,v) ==>
  fcp_apply (MAP frame fp,fcm_value action f)
            (MAP frame xp,fcm_value action x)
            (MAP frame pool,fcm_value action v)
Proof
  rw[fcp_apply_def] >> simp[] >> once_rewrite_tac[GSYM (CONJUNCT1 fcm_commute_value)] >>
  irule fcm_apply_value >> simp[]
QED

Theorem fcm_tree_scope[simp]:
  !t. cfl_scoped m (fcm_tree action t) <=> cfl_scoped m t
Proof Induct >> simp[fcm_tree_def]
QED

Theorem fcm_term_scope[simp]:
  !t. fcp_term_ok m (fcm_term action t) <=> fcp_term_ok m t
Proof Induct >> simp[fcm_term_def,fcp_term_ok_def]
QED

Theorem fcm_value_scope[simp]:
  (!v:'a fc_value. fcp_value_ok m (fcm_value action v) <=> fcp_value_ok m v) /\
  (!env:'a fc_value list. fcp_env_ok m (fcm_env action env) <=> fcp_env_ok m env)
Proof
  ho_match_mp_tac fc_value_induction >> simp[fcm_value_def,fcp_value_ok_def]
QED

Theorem fcm_infer[simp]:
  !t G. fc_infer G (fcm_term action t) = fc_infer G t
Proof Induct >> simp[fcm_term_def,fc_infer_def]
QED

Theorem fcm_value_types[simp]:
  (!v:'a fc_value. fc_value_type (fcm_value action v) = fc_value_type v) /\
  (!env:'a fc_value list. fc_value_types (fcm_env action env) = fc_value_types env)
Proof
  ho_match_mp_tac fc_value_induction >> simp[fcm_value_def,fc_value_type_def]
QED

Theorem fcm_well[simp]:
  fcp_well (MAP frame pool,fcm_value action v) A <=> fcp_well (pool,v) A
Proof simp[fcp_well_def]
QED
