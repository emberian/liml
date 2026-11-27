Theory residentIndexNormal
Ancestors
  residentConversion sorting list arithmetic relation pair

(* Normal forms classify only natural-number observations at all valuations.
   Their operation erases provenance. A normal form is never a certificate. *)
Theorem ix_zero[local]:
  !xs. SUM (MAP cv_zero xs) = 0
Proof
  Induct >> simp[cv_zero_def]
QED

Theorem ix_basis[local]:
  !xs i. SUM (MAP (cv_basis i) xs) = LENGTH (FILTER ($= i) xs)
Proof
  Induct >> simp[cv_basis_def] >> rw[] >> simp[]
QED

Theorem ix_value_class[local]:
  (!e. cv_value e (p:num # num list) = cv_value e q) <=>
  FST p = FST q /\ PERM (SND p) (SND q)
Proof
  eq_tac >-
    (strip_tac >>
     `FST p = FST q` by
       (first_x_assum (qspec_then `cv_zero` mp_tac) >> simp[cv_value_def,ix_zero]) >>
     simp[PERM_alt] >> gen_tac >>
     first_x_assum (qspec_then `cv_basis x` mp_tac) >>
     simp[cv_value_def,ix_basis]) >>
  rw[cv_value_def] >> metis_tac[PERM_MAP,PERM_SUM]
QED

Theorem ix_class:
  cv_index_equal t u <=>
    FST (cv_affine t) = FST (cv_affine u) /\
    PERM (SND (cv_affine t)) (SND (cv_affine u))
Proof
  rewrite_tac[cv_index_equal_exact,GSYM cv_affine_denotes,ix_value_class]
QED

Definition ix_normal_def:
  ix_normal t = (FST (cv_affine t), QSORT $<= (SND (cv_affine t)))
End

Theorem ix_sort_eq[local]:
  !xs ys:num list. (QSORT $<= xs = QSORT $<= ys) <=> PERM xs ys
Proof
  irule QSORT_eq_if_PERM >>
  simp[total_def,transitive_def,antisymmetric_def] >> decide_tac
QED

Theorem ix_normal_exact:
  (ix_normal t = ix_normal u) <=> cv_index_equal t u
Proof
  simp[ix_normal_def,ix_class,ix_sort_eq]
QED

Definition ix_reify_def:
  ix_reify (c,xs) = FOLDR (λi t. RAdd (RVar i) t) (RLit c) xs
End

Theorem ix_affine_reify[simp]:
  !p. cv_affine (ix_reify p) = p
Proof
  Cases >> Induct_on `r` >> fs[ix_reify_def,cv_affine_def,cv_poly_def]
QED

Theorem ix_reify_normal:
  cv_index_equal (ix_reify (ix_normal t)) t
Proof
  simp[ix_class,ix_normal_def] >> metis_tac[QSORT_PERM,PERM_SYM]
QED

Definition ix_normalize_def:
  ix_normalize t = ix_reify (ix_normal t)
End

Theorem ix_normalize_denotes:
  rc_eval e (ix_normalize t) = rc_eval e t
Proof
  metis_tac[ix_normalize_def,ix_reify_normal,cv_index_equal_exact]
QED

Theorem ix_normalize_exact:
  (ix_normalize t = ix_normalize u) <=> cv_index_equal t u
Proof
  rw[ix_normalize_def,GSYM ix_normal_exact] >> metis_tac[ix_affine_reify]
QED

Theorem ix_normalize_idempotent[simp]:
  ix_normalize (ix_normalize t) = ix_normalize t
Proof
  simp[ix_normalize_exact,Once ix_normalize_def,ix_reify_normal]
QED

Theorem ix_substitution_normal:
  ix_normalize (rc_sub s (ix_normalize t)) = ix_normalize (rc_sub s t)
Proof
  rw[ix_normalize_exact] >> irule cv_index_sub >>
  simp[ix_normalize_def,ix_reify_normal]
QED

(* Distinct register/query addresses may store the same payload. Numeric
   normalisation can identify their payloads; ground type conversion still
   distinguishes their addresses. *)
Theorem ix_provenance_boundary:
  ix_normalize (RKnown 1 2 7) = ix_normalize (RKnown 8 9 7) /\
  ~cv_type_equal (RGround (RLit 1) (RLit 2)) (RGround (RLit 8) (RLit 9))
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentIndexNormal");
