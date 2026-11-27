Theory residentSubstitutionEquality
Ancestors
  residentConvertedSubstitution residentConvertedTyping residentConversion
  residentCalculus residentChecker list arithmetic option

(* Substitutions are functions on all de Bruijn indices. Equality of arrows
   compares only the variables declared by their source telescope. *)
Definition cv_par_equal_def:
  cv_par_equal G s d <=>
    !i. i < LENGTH G ==> cv_index_equal (s i) (d i)
End
Definition cv_env_agree_def:
  cv_env_agree G (e:num -> num) d <=> !i. i < LENGTH G ==> e i = d i
End
Theorem cv_lookup_bound:
  !G i. IS_SOME (rc_lookup G i) <=> i < LENGTH G
Proof
  Induct >> Cases_on `i` >> simp[IS_SOME_EXISTS,AllCaseEqs()] >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED
Theorem cv_agree_cons[local]:
  cv_env_agree G e d /\ a = b ==>
  cv_env_agree (A::G) (rc_cons a e) (rc_cons b d)
Proof
  rw[cv_env_agree_def] >> Cases_on `i` >> gvs[]
QED
Theorem cv_synth_reads_context:
  !G t A. cv_synth J G t A ==>
    !e d. cv_env_agree G e d ==> rc_eval e t = rc_eval d t
Proof
  ho_match_mp_tac cv_synth_ind >> simp[] >> rpt strip_tac
  >- metis_tac[cv_env_agree_def,cv_lookup_bound,optionTheory.IS_SOME_EXISTS]
  >- metis_tac[]
  >> metis_tac[cv_agree_cons]
QED
Theorem cv_equal_substitutions_reindex_term:
  cv_synth J G t A /\ cv_par_equal G s d ==>
  cv_index_equal (rc_sub s t) (rc_sub d t)
Proof
  strip_tac >> rw[cv_index_equal_exact,rc_eval_sub] >>
  irule cv_synth_reads_context >> qexistsl_tac [`A`,`G`,`J`] >>
  simp[cv_env_agree_def] >> metis_tac[cv_par_equal_def,cv_index_equal_exact]
QED
Theorem cv_equal_substitutions_reindex_type:
  cv_wft J G A /\ cv_par_equal G s d ==>
  cv_type_equal (rc_tsub s A) (rc_tsub d A)
Proof
  Cases_on `A` >> simp[cv_wft_def,cv_type_equal_def,cv_infer_exact] >>
  metis_tac[cv_equal_substitutions_reindex_term]
QED
Theorem cv_reindex_congruence:
  cv_wft J G A /\ cv_type_equal A B /\ cv_par_equal G s d ==>
  cv_type_equal (rc_tsub s A) (rc_tsub d B)
Proof
  metis_tac[cv_equal_substitutions_reindex_type,cv_type_tsub,cv_type_trans]
QED
Theorem cv_par_equivalence:
  cv_par_equal G s s /\
  (cv_par_equal G s d <=> cv_par_equal G d s) /\
  (cv_par_equal G s d /\ cv_par_equal G d k ==> cv_par_equal G s k)
Proof
  simp[cv_par_equal_def,cv_index_equal_exact] >> metis_tac[]
QED
Theorem cv_par_horizontal:
  cv_subok J D G s /\ cv_par_equal G s s' /\ cv_par_equal D d d' ==>
  cv_par_equal G (rc_sub d o s) (rc_sub d' o s')
Proof
  strip_tac >> rw[cv_par_equal_def] >>
  `?A. rc_lookup G i = SOME A` by
    metis_tac[cv_lookup_bound,optionTheory.IS_SOME_EXISTS] >>
  `?B. cv_synth J D (s i) B` by metis_tac[cv_subok_def,cv_accept_def] >>
  `cv_index_equal (rc_sub d (s i)) (rc_sub d' (s i))` by
    metis_tac[cv_equal_substitutions_reindex_term] >>
  `cv_index_equal (rc_sub d' (s i)) (rc_sub d' (s' i))` by
    metis_tac[cv_index_sub,cv_par_equal_def] >>
  fs[cv_index_equal_exact]
QED

(* Equal observations of a proof and a numeral cannot authorize the numeral.
   A changed admission cut can also reject the original proof itself. *)
Theorem cv_parallel_equality_keeps_admission:
  let J = [(4,5,9)]; A = RGround (RLit 4) (RLit 5); p = RKnown 4 5 9 in
    cv_index_equal p (RLit 9) /\ cv_decide J [] p A /\
    ~cv_decide J [] (RLit 9) A /\ ~cv_decide [] [] p A
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentSubstitutionEquality");
