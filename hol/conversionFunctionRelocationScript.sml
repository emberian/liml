Theory conversionFunctionRelocation
Ancestors
  conversionFunctionPackageTyping conversionFunctionPackage conversionFunction
  conversionFunctionLinkSyntax list option pair arithmetic combin

(* Repacking the value one more time is ordinary composition of lexical
   address maps; the host's relative phases remain dynamic at every stage. *)
Theorem fcp_map_compose:
  (!v:'a fc_value. fcp_mapval g (fcp_mapval f v) = fcp_mapval (g o f) v) /\
  (!xs:'a fc_value list. fcp_env g (fcp_env f xs) = fcp_env (g o f) xs)
Proof
  `!r. cfl_map_ref g (cfl_map_ref f r) = cfl_map_ref (g o f) r`
     by (Cases >> simp[cfl_map_ref_def]) >>
  `!p. cfl_map g (cfl_map f p) = cfl_map (g o f) p`
     by (Induct >> simp[cfl_map_def]) >>
  `!t. fcp_term g (fcp_term f t) = fcp_term (g o f) t`
     by (Induct >> simp[fcp_term_def]) >>
  ho_match_mp_tac fc_value_induction >> simp[fcp_mapval_def]
QED

Triviality fcp_lookup_map:
  !xs i. oEL i (fcp_env f xs) = OPTION_MAP (fcp_mapval f) (oEL i xs)
Proof Induct >> simp[oEL_def,fcp_mapval_def] >> rw[]
QED

(* The finite elaborator exposes exhaustion as well as success. Its exact
   height budget is invariant under address relocation even for untyped code. *)
Theorem fcp_run_equivariant:
  !n env t. fc_run n (fcp_env f env) (fcp_term f t) =
            OPTION_MAP (fcp_mapval f) (fc_run n env t)
Proof
  Induct >- simp[fc_run_def] >> rpt gen_tac >>
  Cases_on `t` >>
  simp[fc_run_def,fcp_term_def,fcp_mapval_def,fcp_lookup_map,cfl_map_def] >>
  rpt (CASE_TAC >> gvs[fcp_mapval_def,cfl_map_def,fcp_join]) >> metis_tac[fcp_mapval_def]
QED

(* A published application can itself become an argument elsewhere. *)
Theorem fcp_shift_application:
  fcp_apply (fp,fn) (xp,arg) (pool,v) ==>
  fc_apply (fcp_mapval g fn)
           (fcp_mapval (g o ($+ (LENGTH fp))) arg)
           (fcp_mapval g v)
Proof
  pure_rewrite_tac[fcp_apply_def] >> strip_tac >>
  pure_rewrite_tac[GSYM (CONJUNCT1 fcp_map_compose)] >>
  irule fcp_apply_map >> first_assum ACCEPT_TAC
QED
