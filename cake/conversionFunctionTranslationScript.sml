Theory conversionFunctionTranslation
Ancestors
  conversionFunctionCodecTranslate conversionFunctionAdmission conversionFunctionService
  conversionFunctionCodec conversionFunctionPackage ml_translator std_prelude exportEncoding
Libs
  preamble ml_translatorLib

(* This is a separately deployable CakeML closure. A host can hand its
   script-valued output to the ordinary opcode-33 effect worker. *)
val _ = translation_extends "conversionFunctionCodecTranslate";
val _ = use_full_type_names := false;
val _ = translate conversionFunctionAdmissionTheory.fcw_receive_def;
val _ = translate conversionFunctionAdmissionTheory.fcw_apply_words_def;

val _ = next_ml_names := ["fct_service"];
val service_cert = translate fct_service_def;
val _ = if null (hyp service_cert) andalso
           aconv (concl service_cert) “(LIST_TYPE NUM --> LIST_TYPE NUM) fct_service fct_service_v”
        then () else raise Fail "fct_service acquired a calling precondition";
Theorem fct_service_certificate = service_cert

val service_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val assembled = ml_progLib.get_prog service_state;
Definition fct_ast_def:
  fct_ast = ^assembled
End

Theorem fct_declarations =
  ml_progLib.get_Decls_thm service_state |> PURE_REWRITE_RULE [GSYM fct_ast_def]

val service_env = List.nth (snd (strip_comb (concl fct_declarations)), 3);
Theorem fct_lookup =
  ml_progLib.nsLookup_conv “nsLookup ^service_env.v (Short «fct_service»)”

Theorem fct_input_roundtrip =
  Q.INST [`ds` |-> `fct_ast`] exportEncodingTheory.serialize_kernel_roundtrip

Triviality fct_returns_overlap:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Triviality fct_words_injective:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

val fct_input_rep = MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)
  |> REWRITE_RULE [IsTypeRep_def];

Theorem fct_returns_exact:
  AppReturns (LIST_TYPE NUM ws) fct_service_v (LIST_TYPE NUM out) ⇔ fct_service ws = out
Proof
  ‘AppReturns (LIST_TYPE NUM ws) fct_service_v (LIST_TYPE NUM (fct_service ws))’
    by simp[BETA_RULE (REWRITE_RULE [Arrow_def] service_cert)] >>
  reverse eq_tac >- (strip_tac >> gvs[]) >> strip_tac >>
  ‘?u. LIST_TYPE NUM out u /\ LIST_TYPE NUM (fct_service ws) u’
    by metis_tac[fct_returns_overlap,fct_input_rep] >>
  metis_tac[fct_words_injective]
QED

Theorem translated_fct_application:
  (∃k. AppReturns (LIST_TYPE NUM (fcw_node k [fw;xw])) fct_service_v
                  (LIST_TYPE NUM (1::result))) ⇔
    ∃A B fp f xp x pool v.
      fcw_receive fw = SOME (FCArrow A B,fp,f) ∧ fcw_receive xw = SOME (A,xp,x) ∧
      fcp_apply (fp,f) (xp,x) (pool,v) ∧ result = fcw_package I I (pool,v)
Proof simp[fct_returns_exact,fct_received_graph]
QED

Theorem fct_application_return:
  AppReturns (LIST_TYPE NUM (fcw_node k [fw;xw])) fct_service_v
             (LIST_TYPE NUM (1::result)) ⇔ fcw_apply_words k fw xw = SOME result
Proof simp[fct_returns_exact,fct_call,AllCaseEqs()]
QED
