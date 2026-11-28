Theory conversionFunctionService
Ancestors
  conversionFunctionAdmission conversionFunctionCodec conversionFunctionPackageTotal
  conversionFunctionPackage conversionFunctionValue conversionFunction list option pair

(* The leading word is an exact formation depth. A counted batch binds
   the two packages, including all of each package's own lexical frames. *)
Definition fct_service_def:
  fct_service ws =
    case fcw_read_node ws of
      SOME (k,[fw;xw]) =>
        (case fcw_apply_words k fw xw of NONE => [] | SOME vw => 1::vw)
    | _ => []
End

Theorem fct_call:
  fct_service (fcw_node k [fw;xw]) =
    case fcw_apply_words k fw xw of NONE => [] | SOME vw => 1::vw
Proof simp[fct_service_def]
QED

Theorem fct_success:
  fct_service ws = 1::result ⇔
    ∃k fw xw. ws = fcw_node k [fw;xw] ∧ fcw_apply_words k fw xw = SOME result
Proof
  eq_tac >- (simp[fct_service_def,AllCaseEqs()] >> metis_tac[fcw_read_node_exact]) >>
  rw[] >> simp[fct_call]
QED

Theorem fct_received_graph:
  (∃k. fct_service (fcw_node k [fw;xw]) = 1::result) ⇔
    ∃A B fp f xp x pool v.
      fcw_receive fw = SOME (FCArrow A B,fp,f) ∧ fcw_receive xw = SOME (A,xp,x) ∧
      fcp_apply (fp,f) (xp,x) (pool,v) ∧ result = fcw_package I I (pool,v)
Proof
  simp[fct_call,AllCaseEqs(),fcw_apply_words_exact]
QED
