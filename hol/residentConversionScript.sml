Theory residentConversion
Ancestors
  residentCalculus arithmetic list sorting combin pair

(* A constant and a list of variable occurrences give a proof model of the
   affine fragment. The deciding algorithm below evaluates at finitely many
   points directly; it does not expand this list when lets duplicate input. *)
Definition cv_value_def:
  cv_value e p = FST p + SUM (MAP e (SND p))
End

Definition cv_poly_def:
  cv_poly E (RVar i) = E i /\
  cv_poly E (RLit n) = (n,[]) /\
  cv_poly E (RAdd a b) =
    (FST (cv_poly E a) + FST (cv_poly E b), SND (cv_poly E a) ++ SND (cv_poly E b)) /\
  cv_poly E (RLet a b) = cv_poly (rc_cons (cv_poly E a) E) b /\
  cv_poly E (RKnown r q p) = (p,[]) /\
  cv_poly E (RSeal r q p) = cv_poly E p
End

Theorem cv_value_cons[local]:
  cv_value e o rc_cons p E = rc_cons (cv_value e p) (cv_value e o E)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem cv_value_plus[local]:
  cv_value e (FST p + FST q, SND p ++ SND q) = cv_value e p + cv_value e q
Proof
  simp[cv_value_def,SUM_APPEND] >> decide_tac
QED

Theorem cv_poly_denotes:
  !t E e. cv_value e (cv_poly E t) = rc_eval (cv_value e o E) t
Proof
  Induct >> simp[cv_poly_def,cv_value_cons,cv_value_plus] >> simp[cv_value_def]
QED

Definition cv_affine_def:
  cv_affine t = cv_poly (λi. (0n,[i])) t
End

Theorem cv_affine_denotes:
  cv_value e (cv_affine t) = rc_eval e t
Proof
  simp[cv_affine_def,cv_poly_denotes] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,cv_value_def]
QED

Definition cv_zero_def:
  cv_zero (i:num) = 0n
End
Definition cv_basis_def:
  cv_basis i (j:num) = if i = j then 1n else 0
End

Theorem cv_sum_zero[local]:
  !xs. SUM (MAP cv_zero xs) = 0
Proof
  Induct >> simp[cv_zero_def]
QED
Theorem cv_sum_basis[local]:
  !xs i. SUM (MAP (cv_basis i) xs) = LENGTH (FILTER ($= i) xs)
Proof
  Induct >> simp[cv_basis_def] >> rw[] >> simp[]
QED

Theorem cv_affine_ext:
  (!e. cv_value e p = cv_value e q) <=>
  cv_value cv_zero p = cv_value cv_zero q /\
  !i. cv_value (cv_basis i) p = cv_value (cv_basis i) q
Proof
  eq_tac >> rw[] >>
  fs[cv_value_def,cv_sum_zero,cv_sum_basis] >>
  qpat_x_assum `FST p = FST q` (fn th => fs[th]) >>
  `PERM (SND p) (SND q)` by simp[PERM_alt] >>
  metis_tac[PERM_SUM,PERM_MAP]
QED

(* A finite over-approximation to the free indices. Let removes a binder.
   PRE 0 may retain an unused coefficient; testing it is harmless. *)
Definition cv_support_def:
  cv_support (RVar i) = [i] /\
  cv_support (RLit n) = [] /\
  cv_support (RAdd a b) = cv_support a ++ cv_support b /\
  cv_support (RLet a b) = cv_support a ++ MAP PRE (cv_support b) /\
  cv_support (RKnown r q p) = [] /\
  cv_support (RSeal r q p) = cv_support p
End

Theorem cv_eval_support:
  !t e d. (!i. MEM i (cv_support t) ==> e i = d i) ==>
          rc_eval e t = rc_eval d t
Proof
  Induct >> simp[cv_support_def,MEM_MAP] >> rpt strip_tac >>
  TRY (rpt AP_TERM_TAC >> metis_tac[]) >>
  first_x_assum irule >> Cases >> simp[] >> metis_tac[prim_recTheory.PRE]
QED

Definition cv_index_equal_def:
  cv_index_equal t u <=>
    rc_eval cv_zero t = rc_eval cv_zero u /\
    EVERY (λi. rc_eval (cv_basis i) t = rc_eval (cv_basis i) u)
          (cv_support t ++ cv_support u)
End

Theorem cv_index_equal_exact:
  cv_index_equal t u <=> !e. rc_eval e t = rc_eval e u
Proof
  simp[cv_index_equal_def,EVERY_MEM] >> reverse eq_tac >- metis_tac[] >>
  strip_tac >> simp[GSYM cv_affine_denotes,cv_affine_ext] >>
  simp[cv_affine_denotes] >> gen_tac >>
  Cases_on `MEM i (cv_support t) \/ MEM i (cv_support u)` >- metis_tac[] >>
  `rc_eval (cv_basis i) t = rc_eval cv_zero t` by
    (irule cv_eval_support >> rw[cv_basis_def,cv_zero_def] >> metis_tac[]) >>
  `rc_eval (cv_basis i) u = rc_eval cv_zero u` by
    (irule cv_eval_support >> rw[cv_basis_def,cv_zero_def] >> metis_tac[]) >>
  simp[]
QED

Definition cv_type_equal_def:
  cv_type_equal RNat RNat = T /\
  cv_type_equal RNat (RGround r q) = F /\
  cv_type_equal (RGround r q) RNat = F /\
  cv_type_equal (RGround r q) (RGround s p) = (cv_index_equal r s /\ cv_index_equal q p)
End

Theorem cv_index_refl[simp]:
  cv_index_equal t t
Proof
  simp[cv_index_equal_exact]
QED

Theorem cv_type_refl[simp]:
  cv_type_equal A A
Proof
  Cases_on `A` >> simp[cv_type_equal_def]
QED

Theorem cv_type_sym:
  cv_type_equal A B <=> cv_type_equal B A
Proof
  Cases_on `A` >> Cases_on `B` >> simp[cv_type_equal_def,cv_index_equal_exact] >> metis_tac[]
QED

Theorem cv_type_trans:
  cv_type_equal A B /\ cv_type_equal B C ==> cv_type_equal A C
Proof
  Cases_on `A` >> Cases_on `B` >> Cases_on `C` >>
  simp[cv_type_equal_def,cv_index_equal_exact] >> metis_tac[]
QED

Theorem cv_type_nat[simp]:
  (cv_type_equal A RNat <=> A = RNat) /\
  (cv_type_equal RNat A <=> A = RNat)
Proof
  Cases_on `A` >> simp[cv_type_equal_def]
QED

Theorem cv_index_sub:
  cv_index_equal a b ==> cv_index_equal (rc_sub s a) (rc_sub s b)
Proof
  simp[cv_index_equal_exact,rc_eval_sub]
QED
Theorem cv_type_tsub:
  cv_type_equal A B ==> cv_type_equal (rc_tsub s A) (rc_tsub s B)
Proof
  Cases_on `A` >> Cases_on `B` >>
  simp[cv_type_equal_def] >> metis_tac[cv_index_sub]
QED
Theorem cv_type_tren:
  cv_type_equal A B ==> cv_type_equal (rc_tren f A) (rc_tren f B)
Proof
  Cases_on `A` >> Cases_on `B` >>
  simp[cv_type_equal_def,cv_index_equal_exact,rc_eval_ren]
QED

Theorem cv_type_sem:
  cv_type_equal A B ==> (rc_sem_type J e A v <=> rc_sem_type J e B v)
Proof
  Cases_on `A` >> Cases_on `B` >>
  simp[cv_type_equal_def,cv_index_equal_exact]
QED

(* Varying the admitted store separates distinct interpretation indices.
   Fixing a single store could collapse e.g. all currently empty fibers. *)
Theorem cv_ground_separated[local]:
  (!J e (v:num). J (rc_eval e a) (rc_eval e b) v <=> J (rc_eval e c) (rc_eval e d) v) ==>
  cv_type_equal (RGround a b) (RGround c d)
Proof
  rw[cv_type_equal_def,cv_index_equal_exact] >>
  first_x_assum (qspecl_then [`λx y (v:num). x = rc_eval e a /\ y = rc_eval e b`,`e`,`0`] mp_tac) >>
  simp[]
QED

Theorem cv_type_fully_abstract:
  cv_type_equal A B <=> !J e (v:num). rc_sem_type J e A v = rc_sem_type J e B v
Proof
  eq_tac >- metis_tac[cv_type_sem] >>
  Cases_on `A` >> Cases_on `B` >> simp[cv_type_equal_def] >>
  TRY (qexists_tac `λ(r:num) (q:num) (v:num). F` >> simp[] >> NO_TAC) >>
  metis_tac[cv_ground_separated,cv_type_equal_def]
QED

(* A failed conversion has a finite counterexample. Zero denotes the all-zero
   valuation and SUC i denotes the valuation concentrated at variable i. *)
Definition cv_probe_def[simp]:
  cv_probe 0 = cv_zero /\ cv_probe (SUC i) = cv_basis i
End
Definition cv_counterpoint_def:
  cv_counterpoint t u =
    FIND (λk. rc_eval (cv_probe k) t <> rc_eval (cv_probe k) u)
         (0 :: MAP SUC (cv_support t ++ cv_support u))
End
Theorem cv_find_none[local]:
  !xs. (FIND p xs = NONE <=> EVERY (λx. ~p x) xs)
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED
Theorem cv_find_some[local]:
  !xs. FIND p xs = SOME x ==> MEM x xs /\ p x
Proof
  Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED
Theorem cv_counterpoint_none:
  cv_counterpoint t u = NONE <=> cv_index_equal t u
Proof
  simp[cv_counterpoint_def,cv_find_none,cv_index_equal_def,EVERY_MEM,MEM_MAP] >>
  metis_tac[cv_probe_def]
QED
Theorem cv_counterpoint_separates:
  cv_counterpoint t u = SOME k ==>
  rc_eval (cv_probe k) t <> rc_eval (cv_probe k) u /\
  (k = 0 \/ ?i. k = SUC i /\ (MEM i (cv_support t) \/ MEM i (cv_support u)))
Proof
  simp[cv_counterpoint_def] >> strip_tac >>
  drule cv_find_some >> simp[MEM_MAP] >> metis_tac[]
QED
Theorem cv_open_query_example:
  cv_type_equal (RGround (RVar 1) (RLet (RVar 0) (RAdd (RVar 0) (RLit 0))))
                (RGround (RVar 1) (RVar 0)) /\
  cv_counterpoint (RAdd (RVar 0) (RVar 1)) (RAdd (RVar 0) (RVar 0)) = SOME 1 /\
  ~cv_type_equal RNat (RGround (RLit 4) (RLit 9))
Proof
  EVAL_TAC
QED
val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentConversion");
