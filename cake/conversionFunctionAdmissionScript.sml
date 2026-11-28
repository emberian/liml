Theory conversionFunctionAdmission
Ancestors
  conversionFunctionDecode conversionFunctionCodec conversionFunctionValue
  conversionFunctionPackageTotal conversionFunctionPackageTyping conversionFunctionPackage
  conversionFunctionLinkSyntax conversionFunction
  list option pair combin

(* A structurally correct word stream can still contain an unbound
   variable, an ill-typed latent body, or a capture beyond its own pool.
   A relative phase is checked when the resulting script reaches a cut. *)
Definition fcw_receive_def:
  fcw_receive ws =
    case fcw_get_package ws of
      NONE => NONE
    | SOME (pool,v) =>
        if fcp_value_ok (LENGTH pool) v then
          OPTION_MAP (λA. (A,pool,v)) (fc_value_type v)
        else NONE
End

Theorem fcw_receive_exact:
  fcw_receive ws = SOME (A,pool,v) ⇔
    ws = fcw_package I I (pool,v) ∧ fcp_value_ok (LENGTH pool) v ∧
    fc_value_type v = SOME A
Proof
  simp[fcw_receive_def,AllCaseEqs(),OPTION_MAP_EQ_SOME] >>
  eq_tac >> rw[] >> gvs[fcw_get_package_exact] >> metis_tac[]
QED

Theorem fcw_reject_missing_capture:
  i ≥ LENGTH pool ⇒
  fcw_receive (fcw_package I I (pool,FCAddress (CFCap i))) = NONE
Proof simp[fcw_receive_def,fcp_value_ok_def]
QED

Theorem fcw_receive_relative:
  fcw_receive (fcw_package I I (pool,FCAddress (CFRel ph))) =
  SOME (FCAddrTy,pool,FCAddress (CFRel ph))
Proof simp[fcw_receive_exact,fcp_value_ok_def,fc_value_type_def]
QED

Theorem fcw_reject_open_body:
  fcw_receive (fcw_package I I (pool,FCClosure A (FCVar 1) [])) = NONE
Proof simp[fcw_receive_def,fc_value_type_def,fc_infer_def,fcp_value_ok_def,fcp_term_ok_def,oEL_def]
QED

(* Application accepts two independently published values. The output is a
   complete package that can immediately serve as a later operand. *)
Definition fcw_apply_words_def:
  fcw_apply_words fuel fw xw =
    case (fcw_receive fw, fcw_receive xw) of
      (SOME (FCArrow A B,fp,f), SOME (C,xp,x)) =>
        if C = A then OPTION_MAP (fcw_package I I) (fcp_run fuel (fp,f) (xp,x))
        else NONE
    | _ => NONE
End

Triviality fcw_apply_received:
  fcw_receive fw = SOME (FCArrow A B,fp,f) ∧ fcw_receive xw = SOME (A,xp,x) ⇒
  ((∃k. fcw_apply_words k fw xw = SOME result) ⇔
   ∃pool v. fcp_apply (fp,f) (xp,x) (pool,v) ∧ result = fcw_package I I (pool,v))
Proof
  strip_tac >> simp[fcw_apply_words_def,OPTION_MAP_EQ_SOME,EXISTS_PROD] >>
  metis_tac[fcp_run_matches]
QED

Theorem fcw_apply_words_exact:
  (∃k. fcw_apply_words k fw xw = SOME result) ⇔
  ∃A B fp f xp x pool v.
    fcw_receive fw = SOME (FCArrow A B,fp,f) ∧ fcw_receive xw = SOME (A,xp,x) ∧
    fcp_apply (fp,f) (xp,x) (pool,v) ∧ result = fcw_package I I (pool,v)
Proof
  reverse eq_tac >- metis_tac[fcw_apply_received] >>
  strip_tac >>
  gvs[fcw_apply_words_def,AllCaseEqs(),OPTION_MAP_EQ_SOME,EXISTS_PROD] >>
  metis_tac[fcp_run_matches]
QED

Theorem fcw_received_application_total:
  fcw_receive fw = SOME (FCArrow A B,fp,f) ∧ fcw_receive xw = SOME (A,xp,x) ⇒
  ∃k result v.
    fcw_receive result = SOME (B,fp ++ xp,v) ∧
    fcp_apply (fp,f) (xp,x) (fp ++ xp,v) ∧
    ∀j. k ≤ j ⇒ fcw_apply_words j fw xw = SOME result
Proof
  strip_tac >>
  `fcp_well (fp,f) (FCArrow A B) ∧ fcp_well (xp,x) A`
    by fs[fcw_receive_exact,fcp_well_def] >>
  drule_all fcp_received_total >> strip_tac >>
  qexistsl_tac [`k`,`fcw_package I I (fp ++ xp,v)`,`v`] >>
  rpt conj_tac
  >- (simp[fcw_receive_exact] >> fs[fcp_well_def])
  >- simp[]
  >> rw[fcw_apply_words_def]
QED

(* The function hands its saved address to a received higher-order
   argument. Both operands called their own capture slot zero. *)
Theorem fcw_received_capture_fixture:
  fcw_apply_words 6
    (fcw_package I I ([[7;19]], FCClosure (FCArrow FCAddrTy FCScriptTy)
       (FCApp (FCVar 0) (FCVar 1)) [FCAddress (CFCap 0)]))
    (fcw_package I I ([[8;20]], FCClosure FCAddrTy
       (FCSeq (FCDo (FCVar 0) [3;21]) (FCDo (FCAddr (CFCap 0)) [3;30])) [])) =
  SOME (fcw_package I I ([[7;19];[8;20]], FCCode
    (CFNext (CFCap 0) [3;21] (CFNext (CFCap 1) [3;30] CFStop))))
Proof EVAL_TAC
QED
