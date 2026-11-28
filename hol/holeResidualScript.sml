Theory holeResidual
Ancestors
  holeProtocol residentIndexNormal residentCalculus residentConversion replyProtocolObservation
  combin list pair arithmetic

(* Residual arithmetic is the denotation of the carried fields. Keep their
   evidence manifest in a different component of the same leaf. Erasing an
   irrelevant numerical occurrence must never erase a ground statement. *)
Definition hr_term_def:
  hr_term s t = ix_normalize (rc_sub s t)
End

Theorem hr_term_eval[simp]:
  rc_eval e (hr_term s t) = rc_eval (rc_eval e o s) t
Proof simp[hr_term_def,ix_normalize_denotes,rc_eval_sub]
QED

Definition hr_type_def:
  hr_type s RNat = RNat /\ hr_type s (RGround r k) = RGround (hr_term s r) (hr_term s k)
End

Definition hr_head_def:
  hr_head s HPInvalid = HPInvalid /\ hr_head s (HPRead A) = HPRead (hr_type s A) /\
  hr_head s (HPV A t) = HPV (hr_type s A) (hr_term s t)
End

Definition hr_fact_def:
  hr_fact s (r,k,v) = (hr_term s r,hr_term s k,hr_term s v)
End

Theorem hr_fact_eval:
  hp_fact e (hr_fact s f) = hp_fact (rc_eval e o s) f
Proof PairCases_on `f` >> simp[hp_fact_def,hr_fact_def]
QED

Theorem hr_facts_eval:
  MAP (hp_fact e) (MAP (hr_fact s) ds) = MAP (hp_fact (rc_eval e o s)) ds
Proof Induct_on `ds` >> simp[hr_fact_eval]
QED

Theorem hr_addr:
  hp_addr e (hr_type s A) = hp_addr (rc_eval e o s) A
Proof Cases_on `A` >> simp[hp_addr_def,hr_type_def]
QED

Theorem hr_expose:
  hp_expose e (hr_head s h) (MAP (hr_fact s) ds) = hp_expose (rc_eval e o s) h ds
Proof Cases_on `h` >> simp[hp_expose_def,hr_head_def,hr_addr,hr_facts_eval]
QED

(* A cheap guard decision discharges equal affine forms and distinct
   constant forms. Keeping a test as a residual preserves complete symbolic
   behavior even when a stronger arithmetic calculation could decide it. *)
Definition hr_test_def:
  hr_test x y yes no =
   if x = y \/ yes = no then yes else
   if cv_index_equal x (RLit (rc_eval (K 0) x)) /\ cv_index_equal y (RLit (rc_eval (K 0) y))
   then if rc_eval (K 0) x = rc_eval (K 0) y then yes else no
   else HPTest x y yes no
End

Theorem hr_test_exact:
  hp_run e (hr_test x y yes no) = if rc_eval e x = rc_eval e y then hp_run e yes else hp_run e no
Proof
  simp[hr_test_def,cv_index_equal_exact] >> rw[] >> gvs[hp_run_def] >> metis_tac[]
QED

Definition hr_fill_def:
  hr_fill s (HPLeaf h ds) = HPLeaf (hr_head s h) (MAP (hr_fact s) ds) /\
  hr_fill s (HPTest x y yes no) = hr_test (hr_term s x) (hr_term s y) (hr_fill s yes) (hr_fill s no)
End

Theorem hr_fill_exact:
  !t e. hp_run e (hr_fill s t) = hp_run (rc_eval e o s) t
Proof Induct >> simp[hr_fill_def,hp_run_def,hr_test_exact,hr_expose]
QED

Theorem hr_compose:
  hp_run e (hr_fill s (hr_fill t residual)) = hp_run e (hr_fill (rc_sub s o t) residual)
Proof
  simp[hr_fill_exact] >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,rc_eval_sub]
QED

Theorem hr_native_fill:
  rpo_at fs (hp_pack (hp_run e (hr_fill s (hp_compile G env p slots)))) =
   rpo_screen (REVERSE (MAP (rc_eval (rc_eval e o s)) slots) ++ MAP (rc_eval (rc_eval e o s)) env)
      (rp_inspect G (MAP (rc_eval (rc_eval e o s)) env) p (MAP (rc_eval (rc_eval e o s)) slots) fs)
Proof simp[hr_fill_exact,hp_filling_at_cut]
QED

Definition hr_tests_def:
  hr_tests (HPLeaf h ds) = 0n /\ hr_tests (HPTest a b p q) = SUC (hr_tests p + hr_tests q)
End

Theorem hr_shrinks:
  !residual. hr_tests (hr_fill s residual) <= hr_tests residual
Proof Induct >> simp[hr_tests_def,hr_fill_def,hr_test_def] >> rw[] >> simp[hr_tests_def]
QED
