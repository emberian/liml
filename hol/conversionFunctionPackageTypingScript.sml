Theory conversionFunctionPackageTyping
Ancestors
  conversionFunctionPackage conversionFunctionLink conversionFunctionLinkSyntax
  conversionFunction list option pair arithmetic combin

(* This check ranges over literal code inside a function as well as every
   value in its captured environment. Relative phases stay open for the
   application cut; only lexical addresses must belong to this pool. *)
Definition fcp_term_ok_def:
  fcp_term_ok m (FCVar i) = T /\
  fcp_term_ok m (FCLam A b) = fcp_term_ok m b /\
  fcp_term_ok m (FCApp f x) = (fcp_term_ok m f /\ fcp_term_ok m x) /\
  fcp_term_ok m (FCScript p) = cfl_scoped m p /\
  fcp_term_ok m (FCAddr r) = cfl_valid m r /\
  fcp_term_ok m (FCDo r op) = fcp_term_ok m r /\
  fcp_term_ok m (FCSeq p q) = (fcp_term_ok m p /\ fcp_term_ok m q) /\
  fcp_term_ok m (FCIf r i v p q) = (fcp_term_ok m r /\ fcp_term_ok m p /\ fcp_term_ok m q)
End

Definition fcp_value_ok_def:
  fcp_value_ok m (FCCode p) = cfl_scoped m p /\
  fcp_value_ok m (FCAddress r) = cfl_valid m r /\
  fcp_value_ok m (FCClosure A body env) = (fcp_term_ok m body /\ fcp_env_ok m env) /\
  fcp_env_ok m [] = T /\
  fcp_env_ok m (v::vs) = (fcp_value_ok m v /\ fcp_env_ok m vs)
End

Theorem fcp_env_ok:
  !xs. fcp_env_ok m xs = EVERY (fcp_value_ok m) xs
Proof Induct >> simp[fcp_value_ok_def]
QED

Theorem fcp_ok_lookup:
  fcp_env_ok m xs /\ oEL i xs = SOME v ==> fcp_value_ok m v
Proof simp[fcp_env_ok,EVERY_EL,oEL_EQ_EL] >> metis_tac[]
QED

Theorem fcp_eval_scoped:
  !env t v. fc_eval env t v ==>
  !m. fcp_env_ok m env /\ fcp_term_ok m t ==> fcp_value_ok m v
Proof
  ho_match_mp_tac fc_eval_ind >> simp[fcp_term_ok_def,fcp_value_ok_def] >>
  metis_tac[fcp_ok_lookup,cfl_scoped_join,fcp_value_ok_def]
QED

Theorem fcp_ref_rel:
  (!i. i < m ==> f i < n) /\ cfl_valid m r ==> cfl_valid n (cfl_map_ref f r)
Proof Cases_on `r` >> simp[cfl_map_ref_def]
QED

Theorem fcp_tree_rel:
  (!i. i < m ==> f i < n) ==>
  !p. cfl_scoped m p ==> cfl_scoped n (cfl_map f p)
Proof strip_tac >> Induct >> simp[cfl_map_def] >> metis_tac[fcp_ref_rel]
QED

Theorem fcp_term_rel:
  (!i. i < m ==> f i < n) ==>
  !t. fcp_term_ok m t ==> fcp_term_ok n (fcp_term f t)
Proof
  strip_tac >> Induct >> simp[fcp_term_ok_def,fcp_term_def] >>
  metis_tac[fcp_ref_rel,fcp_tree_rel]
QED

Theorem fcp_val_env_rel:
  (!i. i < m ==> f i < n) ==>
  (!v:'a fc_value. fcp_value_ok m v ==> fcp_value_ok n (fcp_mapval f v)) /\
  (!xs:'a fc_value list. fcp_env_ok m xs ==> fcp_env_ok n (fcp_env f xs))
Proof
  strip_tac >> ho_match_mp_tac fc_value_induction >>
  simp[fcp_value_ok_def,fcp_mapval_def] >> metis_tac[fcp_tree_rel,fcp_ref_rel,fcp_term_rel]
QED

Theorem fcp_map_id:
  (!v:'a fc_value. fcp_mapval I v = v) /\ (!env:'a fc_value list. fcp_env I env = env)
Proof
  `!r. cfl_map_ref I r = r` by (Cases >> simp[cfl_map_ref_def]) >>
  `!p. cfl_map I p = p` by (Induct >> simp[cfl_map_def]) >>
  `!t. fcp_term I t = t` by (Induct >> simp[fcp_term_def]) >>
  ho_match_mp_tac fc_value_induction >> simp[fcp_mapval_def]
QED

Theorem fcp_weaken:
  m <= n ==> (!v:'a fc_value. fcp_value_ok m v ==> fcp_value_ok n v) /\
              (!env:'a fc_value list. fcp_env_ok m env ==> fcp_env_ok n env)
Proof
  strip_tac >>
  qspec_then `I` mp_tac (GEN ``f:num->num`` fcp_val_env_rel) >>
  simp[fcp_map_id] >> disch_then irule >> decide_tac
QED

Theorem fcp_shift_arg:
  fcp_value_ok m arg ==> fcp_value_ok (n+m) (fcp_mapval ($+ n) arg)
Proof
  strip_tac >> irule (fcp_val_env_rel |> UNDISCH |> CONJUNCT1 |> SPEC_ALL |> DISCH_ALL |>
                     SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
  qexists_tac `m` >> simp[]
QED

Theorem fcp_apply_scoped:
  fcp_value_ok (LENGTH fp) f /\ fcp_value_ok (LENGTH xp) x /\
  fcp_apply (fp,f) (xp,x) (pool,value) ==>
  fcp_value_ok (LENGTH pool) value
Proof
  strip_tac >>
  `fcp_value_ok (LENGTH fp + LENGTH xp) f` by metis_tac[fcp_weaken,DECIDE ``n <= n+m``] >>
  `fcp_value_ok (LENGTH fp + LENGTH xp) (fcp_mapval ($+ (LENGTH fp)) x)`
    by metis_tac[fcp_shift_arg] >>
  fs[fcp_apply_def,fc_apply_def] >> gvs[fcp_value_ok_def] >>
  metis_tac[fcp_eval_scoped,fcp_value_ok_def]
QED
