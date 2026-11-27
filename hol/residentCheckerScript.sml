Theory residentChecker
Ancestors
  residentCalculus list arithmetic option

(* Checking is relative to the current custodian's evidence relation. No
   network read or proof search takes place during type conversion. *)
Definition rc_infer_def:
  rc_infer J G (RVar i) = rc_lookup G i /\
  rc_infer J G (RLit n) = SOME RNat /\
  rc_infer J G (RAdd u v) =
    (if rc_infer J G u = SOME RNat /\ rc_infer J G v = SOME RNat
     then SOME RNat else NONE) /\
  rc_infer J G (RLet u v) =
    (case rc_infer J G u of NONE => NONE
     | SOME A => OPTION_MAP (rc_tsub (rc_one u)) (rc_infer J (A::G) v)) /\
  rc_infer J G (RKnown r q p) =
    (if J r q p then SOME (RGround (RLit r) (RLit q)) else NONE) /\
  rc_infer J G (RSeal r q p) =
    (if rc_infer J G r = SOME RNat /\ rc_infer J G q = SOME RNat /\
        rc_infer J G p = SOME (RGround r q)
     then SOME (RGround r q) else NONE)
End

Theorem rc_has_shape:
  (rc_has J G (RVar i) A <=> rc_lookup G i = SOME A) /\
  (rc_has J G (RLit n) A <=> A = RNat) /\
  (rc_has J G (RAdd u v) A <=>
    A = RNat /\ rc_has J G u RNat /\ rc_has J G v RNat) /\
  (rc_has J G (RLet u v) A <=>
    ?B C. rc_has J G u B /\ rc_has J (B::G) v C /\ A = rc_tsub (rc_one u) C) /\
  (rc_has J G (RKnown nr nq np) A <=> A = RGround (RLit nr) (RLit nq) /\ J nr nq np) /\
  (rc_has J G (RSeal r q p) A <=>
    A = RGround r q /\ rc_has J G r RNat /\ rc_has J G q RNat /\ rc_has J G p (RGround r q))
Proof
  rpt conj_tac >> CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [rc_has_cases])) >> simp[] >> metis_tac[]
QED

Theorem rc_infer_exact:
  !t G A. rc_infer J G t = SOME A <=> rc_has J G t A
Proof
  Induct >> rw[rc_infer_def,rc_has_shape,AllCaseEqs()] >> metis_tac[]
QED

Theorem rc_infer_reject_exact:
  rc_infer J G t = NONE <=> !A. ~rc_has J G t A
Proof
  Cases_on `rc_infer J G t` >> metis_tac[rc_infer_exact, optionTheory.NOT_SOME_NONE]
QED

Theorem rc_unique_type:
  rc_has J G t A /\ rc_has J G t B ==> A = B
Proof
  metis_tac[rc_infer_exact,optionTheory.SOME_11]
QED

Definition rc_type_check_def:
  rc_type_check J G RNat = T /\
  rc_type_check J G (RGround r q) =
    (rc_infer J G r = SOME RNat /\ rc_infer J G q = SOME RNat)
End

Definition rc_context_check_def:
  rc_context_check J [] = T /\
  rc_context_check J (A::G) = (rc_context_check J G /\ rc_type_check J G A)
End

Theorem rc_type_check_exact:
  rc_type_check J G A <=> rc_wft J G A
Proof
  Cases_on `A` >> simp[rc_type_check_def,rc_wft_def,rc_infer_exact]
QED

Theorem rc_context_check_exact:
  !G. rc_context_check J G <=> rc_wfctx J G
Proof
  Induct >> simp[rc_context_check_def,rc_wfctx_def,rc_type_check_exact]
QED

Definition rc_admits_def:
  rc_admits (facts:(num # num # num) list) r q p <=> MEM (r,q,p) facts
End

Definition rc_decide_def:
  rc_decide facts G t A <=>
    rc_context_check (rc_admits facts) G /\ rc_type_check (rc_admits facts) G A /\
    rc_infer (rc_admits facts) G t = SOME A
End

Theorem rc_decide_exact:
  rc_decide facts G t A <=>
    rc_wfctx (rc_admits facts) G /\ rc_wft (rc_admits facts) G A /\
    rc_has (rc_admits facts) G t A
Proof
  simp[rc_decide_def,rc_context_check_exact,rc_type_check_exact,rc_infer_exact]
QED

(* Arguments and telescope entries both run newest first. Each actual
   argument is checked against a type depending only on the older actuals. *)
Definition rc_list_sub_def:
  rc_list_sub [] i = RVar i /\
  rc_list_sub (a::args) 0 = a /\
  rc_list_sub (a::args) (SUC i) = rc_list_sub args i
End

Definition rc_check_args_def:
  rc_check_args J D [] args = (args = []) /\
  rc_check_args J D (A::G) args =
    case args of [] => F | a::rest =>
      rc_check_args J D G rest /\
      rc_infer J D a = SOME (rc_tsub (rc_list_sub rest) A)
End

Theorem rc_args_shift[local]:
  rc_list_sub (a::args) o SUC = rc_list_sub args
Proof
  simp[FUN_EQ_THM,rc_list_sub_def]
QED

Theorem rc_list_subok_cons:
  rc_subok J D (A::G) (rc_list_sub (a::args)) <=>
    rc_subok J D G (rc_list_sub args) /\ rc_has J D a (rc_tsub (rc_list_sub args) A)
Proof
  simp[rc_subok_def,EQ_IMP_THM] >> conj_tac
  >- (strip_tac >> conj_tac
      >- (rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >>
          simp[rc_list_sub_def,rc_tsub_tren,rc_args_shift])
      >> first_x_assum (qspec_then `0` mp_tac) >>
         simp[rc_list_sub_def,rc_tsub_tren,rc_args_shift])
  >> strip_tac >> Cases >> simp[rc_list_sub_def,rc_tsub_tren,rc_args_shift,AllCaseEqs()] >>
     rpt strip_tac >> gvs[rc_tsub_tren,rc_args_shift] >> metis_tac[]
QED

Theorem rc_checked_substitution_exact:
  !G args. rc_check_args J D G args <=>
    LENGTH args = LENGTH G /\ rc_subok J D G (rc_list_sub args)
Proof
  Induct >> Cases_on `args` >> simp[rc_check_args_def,rc_subok_def,rc_list_subok_cons,rc_infer_exact] >> metis_tac[]
QED

Definition rc_inst_check_def:
  rc_inst_check facts D G args t A B <=>
    rc_decide facts G t A /\ rc_context_check (rc_admits facts) D /\
    rc_check_args (rc_admits facts) D G args /\ B = rc_tsub (rc_list_sub args) A
End

Theorem rc_inst_check_exact:
  rc_inst_check facts D G args t A B <=>
    rc_decide facts G t A /\ rc_wfctx (rc_admits facts) D /\
    LENGTH args = LENGTH G /\ rc_subok (rc_admits facts) D G (rc_list_sub args) /\
    B = rc_tsub (rc_list_sub args) A
Proof
  simp[rc_inst_check_def,rc_context_check_exact,rc_checked_substitution_exact] >> metis_tac[]
QED

Theorem rc_inst_check_sound:
  rc_inst_check facts D G args t A B ==>
  rc_decide facts D (rc_sub (rc_list_sub args) t) B
Proof
  simp[rc_inst_check_exact,rc_decide_exact] >> rw[]
  >- (Cases_on `A` >> fs[] >> metis_tac[rc_substitution,rc_tsub_def])
  >> metis_tac[rc_substitution]
QED

Theorem rc_two_instantiations:
  rc_inst_check facts D G args t A B /\
  rc_inst_check facts E D more (rc_sub (rc_list_sub args) t) B C ==>
  rc_decide facts E (rc_sub (rc_sub (rc_list_sub more) o rc_list_sub args) t) C
Proof
  metis_tac[rc_inst_check_sound,rc_sub_comp]
QED

Theorem rc_checker_cites_admitted_fact:
  rc_decide facts G t (RGround r q) /\ rc_sem_env (rc_admits facts) G env ==>
  MEM (rc_eval env r,rc_eval env q,rc_eval env t) facts
Proof
  metis_tac[rc_decide_exact,rc_grounded_term_requires_evidence,rc_admits_def]
QED

(* Source telescope, newest first: proof of (root,13), root. The body
   enters one more binder, weakening the open root and its proof together. *)
Theorem rc_scoped_receipt_example:
  let G = [RGround (RVar 0) (RLit 13); RNat];
      A = RGround (RVar 1) (RLit 13);
      t = RLet (RLit 5) (RSeal (RVar 2) (RLit 13) (RVar 1));
      p = RKnown 101 13 23;
      facts = [(101n,13n,23n)]
  in
    rc_decide facts G t A /\
    rc_inst_check facts [] G [p; RLit 101] t A (RGround (RLit 101) (RLit 13)) /\
    ~rc_inst_check facts [] G [p; RLit 102] t A (RGround (RLit 102) (RLit 13)) /\
    ~rc_decide [] [] p (RGround (RLit 101) (RLit 13))
Proof
  EVAL_TAC
QED

(* Evaluation uses the environment of checked arguments directly. The
   substitution lemma proves that this computes the very same number as
   allocating and then interpreting the instantiated syntax tree. *)
Definition rc_run_inst_def:
  rc_run_inst facts D G args t A B =
    if D = [] /\ rc_inst_check facts D G args t A B then
      [1n; rc_eval (rc_eval (K 0) o rc_list_sub args) t]
    else [0]
End

Theorem rc_run_inst_exact:
  rc_run_inst facts D G args t A B = [1;v] <=>
    D = [] /\ rc_inst_check facts D G args t A B /\
    rc_eval (K 0) (rc_sub (rc_list_sub args) t) = v
Proof
  rw[rc_run_inst_def,rc_eval_sub] >> metis_tac[]
QED

Theorem rc_run_ground_receipt:
  rc_run_inst facts D G args t A (RGround r q) = [1;v] ==>
    MEM (rc_eval (K 0) r, rc_eval (K 0) q, v) facts
Proof
  rw[rc_run_inst_exact] >>
  imp_res_tac rc_inst_check_sound >>
  metis_tac[rc_checker_cites_admitted_fact,rc_sem_env_def]
QED

Theorem rc_run_receipt_example:
  let G = [RGround (RVar 0) (RLit 13); RNat];
      A = RGround (RVar 1) (RLit 13);
      t = RLet (RLit 5) (RSeal (RVar 2) (RLit 13) (RVar 1));
      p = RKnown 101 13 23
  in
    rc_run_inst [(101n,13n,23n)] [] G [p; RLit 101] t A
       (RGround (RLit 101) (RLit 13)) = [1;23] /\
    rc_run_inst [(101n,13n,23n)] [] G [p; RLit 102] t A
       (RGround (RLit 102) (RLit 13)) = [0]
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentChecker");
