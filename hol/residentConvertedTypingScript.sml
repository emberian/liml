Theory residentConvertedTyping
Ancestors
  residentCalculus residentConversion residentChecker

(* Synthesis determines a representative type. All annotations are checked
   in the caller's telescope before index conversion is attempted. In
   particular, equality of the numeric payloads of two terms does not
   convert RNat to RGround. *)
Inductive cv_synth:
  (!G i A. rc_lookup G i = SOME A ==> cv_synth J G (RVar i) A) /\
  (!G n. cv_synth J G (RLit n) RNat) /\
  (!G a b. cv_synth J G a RNat /\ cv_synth J G b RNat ==>
     cv_synth J G (RAdd a b) RNat) /\
  (!G r q p. J r q p ==>
     cv_synth J G (RKnown r q p) (RGround (RLit r) (RLit q))) /\
  (!G r q p B. cv_synth J G r RNat /\ cv_synth J G q RNat /\
     cv_synth J G p B /\ cv_type_equal B (RGround r q) ==>
     cv_synth J G (RSeal r q p) (RGround r q)) /\
  (!G t u A B. cv_synth J G t A /\ cv_synth J (A::G) u B ==>
     cv_synth J G (RLet t u) (rc_tsub (rc_one t) B))
End

Definition cv_infer_def:
  cv_infer J G (RVar i) = rc_lookup G i /\
  cv_infer J G (RLit n) = SOME RNat /\
  cv_infer J G (RAdd a b) =
    (if cv_infer J G a = SOME RNat /\ cv_infer J G b = SOME RNat
     then SOME RNat else NONE) /\
  cv_infer J G (RLet t u) =
    OPTION_BIND (cv_infer J G t)
      (\A. OPTION_MAP (rc_tsub (rc_one t)) (cv_infer J (A::G) u)) /\
  cv_infer J G (RKnown r q p) =
    (if J r q p then SOME (RGround (RLit r) (RLit q)) else NONE) /\
  cv_infer J G (RSeal r q p) =
    (if cv_infer J G r = SOME RNat /\ cv_infer J G q = SOME RNat /\
        (case cv_infer J G p of NONE => F | SOME B => cv_type_equal B (RGround r q))
     then SOME (RGround r q) else NONE)
End

Theorem cv_synth_shape:
  (cv_synth J G (RVar i) A <=> rc_lookup G i = SOME A) /\
  (cv_synth J G (RLit n) A <=> A = RNat) /\
  (cv_synth J G (RAdd u v) A <=>
    A = RNat /\ cv_synth J G u RNat /\ cv_synth J G v RNat) /\
  (cv_synth J G (RLet u v) A <=>
    ?B C. cv_synth J G u B /\ cv_synth J (B::G) v C /\ A = rc_tsub (rc_one u) C) /\
  (cv_synth J G (RKnown root query ticket) A <=> A = RGround (RLit root) (RLit query) /\ J root query ticket) /\
  (cv_synth J G (RSeal r q p) A <=>
    A = RGround r q /\ cv_synth J G r RNat /\ cv_synth J G q RNat /\
    ?B. cv_synth J G p B /\ cv_type_equal B (RGround r q))
Proof
  rpt conj_tac >> CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [cv_synth_cases])) >> simp[] >> metis_tac[]
QED

Theorem cv_option_truth[local]:
  (case x of NONE => F | SOME a => f a) <=> ?a. x = SOME a /\ f a
Proof
  Cases_on `x` >> simp[]
QED

Theorem cv_infer_exact:
  !t G A. cv_infer J G t = SOME A <=> cv_synth J G t A
Proof
  Induct >> simp[cv_synth_shape,cv_infer_def,cv_option_truth,AllCaseEqs()] >>
  rpt gen_tac >> rw[] >> metis_tac[]
QED

Theorem cv_principal_unique:
  cv_synth J G t A /\ cv_synth J G t B ==> A = B
Proof
  metis_tac[cv_infer_exact,optionTheory.SOME_11]
QED

Definition cv_accept_def:
  cv_accept J G t A <=> ?B. cv_synth J G t B /\ cv_type_equal B A
End
Definition cv_wft_def:
  cv_wft J G RNat = T /\
  cv_wft J G (RGround r q) =
    (cv_infer J G r = SOME RNat /\ cv_infer J G q = SOME RNat)
End
Definition cv_wfctx_def:
  cv_wfctx J [] = T /\
  cv_wfctx J (A::G) = (cv_wfctx J G /\ cv_wft J G A)
End
Definition cv_decide_def:
  cv_decide facts G t A <=>
    cv_wfctx (rc_admits facts) G /\ cv_wft (rc_admits facts) G A /\
    case cv_infer (rc_admits facts) G t of
      NONE => F | SOME B => cv_type_equal B A
End

Theorem cv_decide_exact:
  cv_decide facts G t A <=>
    cv_wfctx (rc_admits facts) G /\ cv_wft (rc_admits facts) G A /\
    cv_accept (rc_admits facts) G t A
Proof
  simp[cv_decide_def,cv_accept_def,cv_option_truth,cv_infer_exact]
QED

(* Full checking judgement. Conversion of a type preserves the typing of its
   indices. The explicit formation premise prevents an erased, ill-typed
   annotation from using numerical equality to enter the calculus. *)
Definition cv_has_def:
  cv_has J G t A <=> cv_wfctx J G /\ cv_wft J G A /\ cv_accept J G t A
End

Theorem cv_finite_profile_decision:
  cv_decide facts G t A <=> cv_has (rc_admits facts) G t A
Proof
  simp[cv_decide_exact,cv_has_def]
QED

Theorem cv_judgemental_conversion:
  cv_has J G t A /\ cv_wft J G B /\ cv_type_equal A B ==> cv_has J G t B
Proof
  rw[cv_has_def,cv_accept_def] >> metis_tac[cv_type_trans]
QED

Theorem cv_conversion_respects_meaning:
  cv_type_equal A B ==> (rc_sem_type J e A n <=> rc_sem_type J e B n)
Proof
  Cases_on `A` >> Cases_on `B` >> simp[cv_type_equal_def,cv_index_equal_exact] >>
  metis_tac[]
QED

Theorem cv_cons_single[local]:
  rc_eval e o rc_one t = rc_cons (rc_eval e t) e
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Theorem cv_synth_sound:
  !G t A. cv_synth J G t A ==> !e. rc_sem_env J G e ==>
    rc_sem_type J e A (rc_eval e t)
Proof
  ho_match_mp_tac cv_synth_ind >> simp[rc_sem_type_sub,cv_cons_single] >>
  metis_tac[rc_lookup_sound,rc_sem_env_def,rc_env_tail,rc_cons_def,
            cv_conversion_respects_meaning,rc_sem_type_def]
QED

Theorem cv_accept_sound:
  cv_accept J G t A /\ rc_sem_env J G e ==> rc_sem_type J e A (rc_eval e t)
Proof
  rw[cv_accept_def] >> metis_tac[cv_synth_sound,cv_conversion_respects_meaning]
QED

Theorem cv_evidence_requires_current_admission:
  cv_decide facts G t (RGround r q) /\ rc_sem_env (rc_admits facts) G e ==>
  MEM (rc_eval e r,rc_eval e q,rc_eval e t) facts
Proof
  rw[cv_decide_exact] >>
  metis_tac[cv_accept_sound,rc_sem_type_def,rc_admits_def]
QED

Theorem cv_literal_cannot_mint:
  ~cv_decide facts G (RLit n) (RGround r q)
Proof
  simp[cv_decide_def,cv_infer_def,cv_type_equal_def]
QED

Theorem cv_extends_exact_synthesis:
  !G t A. rc_has J G t A ==> cv_synth J G t A
Proof
  ho_match_mp_tac rc_has_ind >> metis_tac[cv_synth_rules,cv_type_refl]
QED

(* The single admitted fact is for root 7 and question 23. A computed
   expression for the same question succeeds; a nearby question and a
   forged evidence annotation in the expected type both fail. *)
Theorem cv_resident_example:
  let facts = [(7,23,91)] in
  let r = RLit 7 in
  let q = RLet (RLit 20) (RAdd (RVar 0) (RLit 3)) in
  let p = RKnown 7 23 91 in
    cv_decide facts [] (RSeal r q p) (RGround r (RLit 23)) /\
    ~cv_decide facts [] (RSeal r (RLit 24) p) (RGround r (RLit 24)) /\
    ~cv_decide facts [] p (RGround r (RKnown 0 0 23))
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentConvertedTyping");
