Theory conversionFunctionEvalTranslate
Ancestors
  conversionFunctionPrelude conversionFunctionPackageTotal conversionFunctionPackage
  conversionFunction conversionFunctionLinkSyntax list option arithmetic
Libs
  preamble ml_translatorLib

val _ = translation_extends "conversionFunctionPrelude";
val _ = use_full_type_names := false;

val _ = map translate [
  cf_join_def, cfl_map_ref_def, cfl_map_def,
  fcp_term_def, fcp_mapval_def, fc_run_def];

(* Materialize addition at its higher-order call site when relocating an
   argument's capture pool. Both package boundaries are part of the result. *)
Theorem fcp_run_staging:
  fcp_run k (fp,fn) (xp,arg) =
    OPTION_MAP (λv. (fp ++ xp,v))
      (fc_run k [fn;fcp_mapval (λi. LENGTH fp + i) arg] (FCApp (FCVar 0) (FCVar 1)))
Proof REWRITE_TAC[fcp_run_def,ETA_THM]
QED

val _ = next_ml_names := ["fcp_run"];
val run_certificate = translate fcp_run_staging;
val _ = if null (hyp run_certificate) andalso
           not (can (find_term (can (match_term “PRECONDITION”))) (concl run_certificate))
        then () else raise Fail "staging evaluator requires a calling precondition";
Theorem fcp_run_certificate = run_certificate
