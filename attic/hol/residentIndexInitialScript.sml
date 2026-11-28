Theory residentIndexInitial
Ancestors
  residentIndexNormal residentConversion residentCalculus sorting rich_list list combin arithmetic

(* A numeral is a sum of copies of a distinguished generator. Each open
   variable is a further generator. Read a word in an arbitrary commutative
   monoid. An empty word denotes its identity. *)
Definition xi_letters_def:
  xi_letters unit g p = MAP g (SND p) ++ REPLICATE (FST p) unit
End

Definition xi_interpret_def:
  xi_interpret mul z unit g t = FOLDR mul z (xi_letters unit g (cv_affine t))
End

Definition xi_hom_def:
  xi_hom mul z unit g h <=>
    (!t v. cv_index_equal t v ==> h t = h v) /\
    (!i. h (RVar i) = g i) /\ h (RLit 0) = z /\ h (RLit 1) = unit /\
    (!a b. h (RAdd a b) = mul (h a) (h b))
End

Theorem xi_fold_append[local]:
  MONOID mul z ==> !xs ys.
    FOLDR mul z (xs ++ ys) = mul (FOLDR mul z xs) (FOLDR mul z ys)
Proof
  simp[MONOID_DEF,ASSOC_DEF,LEFT_ID_DEF,RIGHT_ID_DEF] >>
  strip_tac >> Induct >> simp[]
QED

Theorem xi_letters_convertible[local]:
  cv_index_equal t v ==>
  PERM (xi_letters unit g (cv_affine t)) (xi_letters unit g (cv_affine v))
Proof
  simp[ix_class,xi_letters_def] >> strip_tac >> simp[PERM_APPEND_IFF,PERM_MAP]
QED

Theorem xi_letters_add[local]:
  PERM (xi_letters u g (cv_affine (RAdd a b)))
       (xi_letters u g (cv_affine a) ++ xi_letters u g (cv_affine b))
Proof
  simp[cv_affine_def,cv_poly_def,xi_letters_def,GSYM REPLICATE_APPEND,
       PERM_alt,FILTER_APPEND_DISTRIB] >> decide_tac
QED

Theorem xi_respects:
  MONOID mul z /\ COMM mul /\ cv_index_equal t v ==>
  xi_interpret mul z unit g t = xi_interpret mul z unit g v
Proof
  simp[xi_interpret_def,MONOID_DEF] >> metis_tac[FOLDR_PERM,xi_letters_convertible]
QED

Theorem xi_add:
  MONOID mul z /\ COMM mul ==>
  xi_interpret mul z unit g (RAdd a b) =
  mul (xi_interpret mul z unit g a) (xi_interpret mul z unit g b)
Proof
  simp[xi_interpret_def] >> strip_tac >>
  irule EQ_TRANS >> qexists_tac
    `FOLDR mul z (xi_letters unit g (cv_affine a) ++ xi_letters unit g (cv_affine b))` >>
  metis_tac[xi_letters_add,MONOID_DEF,xi_fold_append,FOLDR_PERM]
QED

Theorem xi_interpret_hom:
  MONOID mul z /\ COMM mul ==> xi_hom mul z unit g (xi_interpret mul z unit g)
Proof
  strip_tac >> rewrite_tac[xi_hom_def] >> rpt conj_tac
  >- (rpt strip_tac >> irule xi_respects >> simp[])
  >- fs[MONOID_DEF,RIGHT_ID_DEF,xi_interpret_def,xi_letters_def,cv_affine_def,
        cv_poly_def,REPLICATE]
  >- simp[xi_interpret_def,xi_letters_def,cv_affine_def,cv_poly_def,REPLICATE]
  >- (`REPLICATE 1 unit = [unit]` by EVAL_TAC >>
      fs[MONOID_DEF,RIGHT_ID_DEF,xi_interpret_def,xi_letters_def,cv_affine_def,cv_poly_def])
  >> rpt gen_tac >> irule xi_add >> simp[]
QED

Theorem xi_literal_word[local]:
  xi_hom mul z unit g h ==> !n. h (RLit n) = FOLDR mul z (REPLICATE n unit)
Proof
  simp[xi_hom_def] >> strip_tac >> Induct >> simp[REPLICATE] >>
  `cv_index_equal (RLit (SUC n)) (RAdd (RLit 1) (RLit n))` by
    simp[cv_index_equal_exact,ADD1] >>
  metis_tac[]
QED

Theorem xi_reify_word[local]:
  xi_hom mul z unit g h ==> !xs k.
    h (ix_reify (k,xs)) = FOLDR mul z (xi_letters unit g (k,xs))
Proof
  strip_tac >> Induct
  >- (simp[ix_reify_def,xi_letters_def] >> metis_tac[xi_literal_word]) >>
  fs[xi_hom_def,ix_reify_def,xi_letters_def] >> simp[]
QED

Theorem xi_unique:
  xi_hom mul z unit g h ==> h = xi_interpret mul z unit g
Proof
  strip_tac >> simp[FUN_EQ_THM,xi_interpret_def] >> gen_tac >>
  `cv_index_equal x (ix_reify (cv_affine x))` by simp[ix_class] >>
  `h x = h (ix_reify (cv_affine x))` by metis_tac[xi_hom_def] >>
  Cases_on `cv_affine x` >> gvs[] >> metis_tac[xi_reify_word]
QED

(* Universal property of the setoid of arithmetic indices. The premise on
   a hom is respect for numeric observation at all valuations. The larger
   constructor-preserving calculus has its own presentation. *)
Theorem xi_initial:
  MONOID mul z /\ COMM mul ==> ?!h. xi_hom mul z unit g h
Proof
  rw[EXISTS_UNIQUE_THM] >> metis_tac[xi_interpret_hom,xi_unique]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentIndexInitial");
