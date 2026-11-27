Theory contextualDynamicChecker
Ancestors
  contextualDynamics residentChecker residentCalculus residentDynamics
  arithmetic combin list option

(* An externally visible result must make sense after the lexical binder is
   removed. PRE constructs the only candidate. Rechecking with SUC detects
   every genuine reference to the removed variable, including under lets. *)
Definition cx_strengthen_def:
  cx_strengthen A =
    let B = rc_tren PRE A in if rc_tren SUC B = A then SOME B else NONE
End

Theorem cx_unshift_shift[simp]:
  rc_tren PRE (rc_tren SUC A) = A
Proof
  `PRE o SUC = I` by simp[FUN_EQ_THM] >>
  Cases_on `A` >> simp[rc_ren_comp]
QED

Theorem cx_strengthen_exact:
  cx_strengthen A = SOME B <=> A = rc_tren SUC B
Proof
  rw[cx_strengthen_def] >> metis_tac[cx_unshift_shift]
QED

Definition cx_infer_def:
  cx_infer J G (CReturn t) = rc_infer J G t /\
  cx_infer J G (CAwait r q) =
    (if rc_infer J G r = SOME RNat /\ rc_infer J G q = SOME RNat
     then SOME (RGround r q) else NONE) /\
  cx_infer J G (CUse r q p) =
    (if rc_infer J G r = SOME RNat /\ rc_infer J G q = SOME RNat /\
        rc_infer J G p = SOME (RGround r q)
     then SOME RNat else NONE) /\
  cx_infer J G (CAlt p q) =
    (if cx_infer J G p = cx_infer J G q then cx_infer J G p else NONE) /\
  cx_infer J G (CBind p q) =
    (case cx_infer J G p of NONE => NONE | SOME A =>
       case cx_infer J (A::G) q of NONE => NONE | SOME C => cx_strengthen C)
End

Theorem cx_has_shape:
  (cx_has J G (CReturn t) A <=> rc_has J G t A) /\
  (cx_has J G (CAwait r q) A <=>
    A = RGround r q /\ rc_has J G r RNat /\ rc_has J G q RNat) /\
  (cx_has J G (CUse r q v) A <=>
    A = RNat /\ rc_has J G r RNat /\ rc_has J G q RNat /\ rc_has J G v (RGround r q)) /\
  (cx_has J G (CAlt p body) A <=> cx_has J G p A /\ cx_has J G body A) /\
  (cx_has J G (CBind p body) A <=>
    ?B. cx_has J G p B /\ cx_has J (B::G) body (rc_tren SUC A))
Proof
  rpt conj_tac >> CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [cx_has_cases])) >> simp[] >> metis_tac[]
QED

Theorem cx_infer_exact:
  !p G A. cx_infer J G p = SOME A <=> cx_has J G p A
Proof
  Induct >> rw[cx_infer_def,cx_has_shape,rc_infer_exact,AllCaseEqs(),cx_strengthen_exact] >>
  metis_tac[cx_strengthen_exact]
QED

Theorem cx_rejection_exact:
  cx_infer J G p = NONE <=> !A. ~cx_has J G p A
Proof
  Cases_on `cx_infer J G p` >> metis_tac[cx_infer_exact,optionTheory.NOT_SOME_NONE]
QED

Theorem cx_checked_run:
  cx_infer J G p = SOME A /\ rc_sem_env J G e /\ cx_run (cx_guard J can H) p e s tr w y ==>
  EVERY (cx_valid_mark J) tr /\ cx_post J e A y
Proof
  metis_tac[cx_infer_exact,cx_effect_soundness,cx_guard_law]
QED

Theorem cx_infer_closed_client:
  cx_infer J [] (cx_client (RLit r) (RLit q)) = SOME RNat
Proof
  simp[cx_infer_exact,cx_client_typed,rc_has_shape]
QED

(* A new query key can be chosen by an effect. Awaiting under that key
   succeeds locally, but its indexed evidence cannot escape the scope in
   which that key was named. The client can use it before returning. *)
Theorem cx_rejects_escaping_index:
  cx_infer J [] (CBind (CReturn (RLit r)) (CAwait (RVar 0) (RLit q))) = NONE
Proof
  simp[cx_infer_def,rc_infer_def,cx_strengthen_def]
QED

Theorem cx_rejects_wrong_index:
  q <> q' ==>
  cx_infer J [] (CBind (CAwait (RLit r) (RLit q))
                    (CUse (RLit r) (RLit q') (RVar 0))) = NONE
Proof
  simp[cx_infer_def,rc_infer_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "contextualDynamicChecker");
