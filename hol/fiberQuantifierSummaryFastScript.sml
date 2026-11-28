Theory fiberQuantifierSummaryFast
Ancestors fiberQuantifierEvidence list option

(* The same member ID denotes the same Boolean at both cuts. The old
   certificate fixes its quantifier result, but need not name any witness. *)
Definition fqsf_compatible_def:
  fqsf_compatible a (old:num list) p prior <=>
    if prior = a then EXISTS (λx. p x <> SOME (~a)) old
    else EVERY (λx. p x <> SOME a) old
End

Definition fqsf_decide_def:
  fqsf_decide a old new p prior =
    if prior = a then
      if EXISTS (λx. p x = SOME a) new \/ EVERY (λx. p x = SOME (~a) \/ MEM x new) old
      then SOME a
      else if EVERY (λx. p x = SOME (~a)) new then SOME (~a) else NONE
    else fqev_decide a (FILTER (λx. ~MEM x old) new) p
End

Triviality fqsf_not_self[local,simp]: (~a <> a) /\ (a <> ~a)
Proof Cases_on `a` >> simp[]
QED

Triviality fqsf_fill_possible:
  (fqev_fill a p x = a <=> p x <> SOME (~a)) /\
  (fqev_fill (~a) p x = ~a <=> p x <> SOME a)
Proof Cases_on `p x` >> Cases_on `a` >> simp[fqev_fill_def]
QED

Triviality fqsf_ext_allows:
  fqev_extends p v /\ v x = b ==> p x <> SOME (~b)
Proof Cases_on `b` >> simp[fqev_extends_def] >> metis_tac[]
QED

Triviality fqsf_compat_abs:
  (?v. fqev_extends p v /\ fqev_eval a old v = a) <=> EXISTS (λx. p x <> SOME (~a)) old
Proof
  simp[fqev_eval_absorb,EXISTS_MEM] >> eq_tac >- metis_tac[fqsf_ext_allows] >>
  strip_tac >> qexists_tac `fqev_fill a p` >> simp[fqev_fill_extends,fqsf_fill_possible] >> metis_tac[]
QED

Triviality fqsf_compat_neu:
  (?v. fqev_extends p v /\ fqev_eval a old v = ~a) <=> EVERY (λx. p x <> SOME a) old
Proof
  simp[fqev_eval_neutral,EVERY_MEM] >> eq_tac
  >- (strip_tac >> gen_tac >> strip_tac >> strip_tac >> fs[fqev_extends_def] >>
      `v x = ~a /\ v x = a` by metis_tac[] >> Cases_on `a` >> fs[]) >>
  strip_tac >> qexists_tac `fqev_fill (~a) p` >> simp[fqev_fill_extends,fqsf_fill_possible]
QED

Theorem fqsf_compatible_exact:
  fqsf_compatible a old p prior <=> ?v. fqev_extends p v /\ fqev_eval a old v = prior
Proof
  Cases_on `prior = a`
  >- (pop_assum SUBST1_TAC >> simp[fqsf_compatible_def,fqsf_compat_abs]) >>
  `prior = ~a` by (Cases_on `a` >> Cases_on `prior` >> fs[]) >>
  pop_assum SUBST1_TAC >> simp[fqsf_compatible_def,fqsf_compat_neu]
QED

(* To refute forced absorption, fill absent readings in the new cut with the
   neutral value and absent readings everywhere else with the absorber. *)
Triviality fqsf_mix_extends:
  fqev_extends p (λx. if MEM x new then fqev_fill (~a) p x else fqev_fill a p x)
Proof
  rw[fqev_extends_def,fqev_fill_def] >> simp[]
QED

Triviality fqsf_lost_model:
  (?v. fqev_extends p v /\ fqev_eval a old v = a /\ fqev_eval a new v = ~a) <=>
    EVERY (λx. p x <> SOME a) new /\ EXISTS (λx. ~MEM x new /\ p x <> SOME (~a)) old
Proof
  simp[fqev_eval_neutral,fqev_eval_absorb,EVERY_MEM,EXISTS_MEM] >> eq_tac >> strip_tac
  >- (conj_tac
      >- (rpt strip_tac >> fs[fqev_extends_def] >>
          rename1 `MEM y new` >>
          `v y = a /\ v y = ~a` by metis_tac[] >> fs[]) >>
      qexists_tac `x` >> metis_tac[fqsf_ext_allows,fqsf_not_self]) >>
  qexists_tac `λx. if MEM x new then fqev_fill (~a) p x else fqev_fill a p x` >>
  simp[fqsf_mix_extends] >> conj_tac
  >- (qexists_tac `x` >> simp[fqsf_fill_possible]) >>
  rw[] >> simp[fqsf_fill_possible]
QED

Theorem fqsf_absorber_forced:
  (!v. fqev_extends p v /\ fqev_eval a old v = a ==> fqev_eval a new v = a) <=>
    EXISTS (λx. p x = SOME a) new \/ EVERY (λx. p x = SOME (~a) \/ MEM x new) old
Proof
  `(!v. fqev_extends p v /\ fqev_eval a old v = a ==> fqev_eval a new v = a) <=>
   ~(?v. fqev_extends p v /\ fqev_eval a old v = a /\ fqev_eval a new v = ~a)`
     by metis_tac[BOOL_CASES_AX] >>
  pop_assum SUBST1_TAC >> pure_rewrite_tac[fqsf_lost_model] >> simp[EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem fqsf_absorber_to_neutral:
  fqsf_compatible a old p a ==>
  ((!v. fqev_extends p v /\ fqev_eval a old v = a ==> fqev_eval a new v = ~a) <=>
   EVERY (λx. p x = SOME (~a)) new)
Proof
  simp[fqsf_compatible_def,EXISTS_MEM,EVERY_MEM] >> strip_tac >> eq_tac >> strip_tac
  >- (first_x_assum (qspec_then `fqev_fill a p` mp_tac) >>
      simp[fqev_fill_extends,fqev_eval_absorb,fqev_eval_neutral,fqsf_fill_possible,fqev_fill_neutral] >>
      metis_tac[]) >>
  rw[fqev_eval_neutral] >> fs[fqev_extends_def] >> metis_tac[]
QED

Triviality fqsf_neutral_restrict:
  fqev_eval a old v = ~a ==>
  fqev_eval a new v = fqev_eval a (FILTER (λx. ~MEM x old) new) v
Proof
  rewrite_tac[fqev_eval_neutral] >> strip_tac >> simp[fqev_eval_def,EXISTS_MEM,MEM_FILTER] >>
  `(?x. MEM x new /\ v x = a) <=> (?x. (~MEM x old /\ MEM x new) /\ v x = a)`
    by metis_tac[BOOL_CASES_AX] >> metis_tac[]
QED

Triviality fqsf_pin_extends:
  (!x. MEM x old ==> p x <> SOME a) /\ fqev_extends p v ==>
    fqev_extends p (λx. if MEM x old then ~a else v x)
Proof
  simp[fqev_extends_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM x old` >> simp[] >- (Cases_on `b` >> Cases_on `a` >> fs[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality fqsf_agree:
  (!x. MEM x xs ==> v x = w x) ==> fqev_eval a xs v = fqev_eval a xs w
Proof simp[fqev_eval_def,EXISTS_MEM] >> metis_tac[]
QED

Theorem fqsf_neutral_additions:
  fqsf_compatible a old p (~a) ==>
  (fqev_decide a (FILTER (λx. ~MEM x old) new) p = SOME b <=>
   !v. fqev_extends p v /\ fqev_eval a old v = ~a ==> fqev_eval a new v = b)
Proof
  simp[fqev_exact,fqsf_compatible_def,EVERY_MEM] >> strip_tac >> eq_tac
  >- (strip_tac >> gen_tac >> strip_tac >>
      `fqev_eval a new v = fqev_eval a (FILTER (λx. ~MEM x old) new) v`
        by (irule fqsf_neutral_restrict >> simp[]) >> metis_tac[]) >>
  strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `w = λx. if MEM x old then ~a else v x` >>
  `fqev_extends p w` by (unabbrev_all_tac >> irule fqsf_pin_extends >> simp[]) >>
  `fqev_eval a old w = ~a` by simp[fqev_eval_neutral,Abbr`w`] >>
  `fqev_eval a new w = b` by metis_tac[] >>
  `fqev_eval a (FILTER (λx. ~MEM x old) new) w = b` by metis_tac[fqsf_neutral_restrict] >>
  pop_assum (SUBST1_TAC o SYM) >> irule fqsf_agree >> simp[MEM_FILTER,Abbr`w`]
QED

Triviality fqsf_classify:
  !pred f. (?v. pred v) ==>
  ((if (!v. pred v ==> f v = a) then SOME a
    else if (!v. pred v ==> f v = ~a) then SOME (~a) else NONE) = SOME b <=>
   !v. pred v ==> f v = b)
Proof rpt gen_tac >> Cases_on `a` >> Cases_on `b` >> simp[] >> strip_tac >> rw[] >> metis_tac[]
QED

Theorem fqsf_exact:
  (?u. fqev_extends p u /\ fqev_eval a old u = prior) ==>
  (fqsf_decide a old new p prior = SOME b <=>
   !v. fqev_extends p v /\ fqev_eval a old v = prior ==> fqev_eval a new v = b)
Proof
  strip_tac >> Cases_on `prior = a`
  >- (pop_assum SUBST_ALL_TAC >>
      `fqsf_compatible a old p a` by metis_tac[fqsf_compatible_exact] >>
      `EVERY (λx. p x = SOME (~a)) new <=>
        (!v. fqev_extends p v /\ fqev_eval a old v = a ==> fqev_eval a new v = ~a)`
        by metis_tac[fqsf_absorber_to_neutral] >>
      pop_assum (fn th => pure_rewrite_tac[fqsf_decide_def,REFL_CLAUSE,COND_CLAUSES,
                                           GSYM fqsf_absorber_forced,th]) >>
      irule (BETA_RULE (Q.ISPECL [`λv. fqev_extends p v /\ fqev_eval a old v = a`,
                                  `fqev_eval a new`] fqsf_classify)) >> metis_tac[]) >>
  `prior = ~a` by (Cases_on `a` >> Cases_on `prior` >> fs[]) >> pop_assum SUBST_ALL_TAC >>
  `fqsf_compatible a old p (~a)` by (rewrite_tac[fqsf_compatible_exact] >> qexists_tac `u` >> simp[]) >>
  simp[fqsf_decide_def,fqsf_neutral_additions]
QED

Theorem fqsf_examples:
  fqsf_decide T [2;3] [2] (λx. if x = 3 then SOME F else NONE) T = SOME T /\
  fqsf_decide T [2;3] [2] (K NONE) T = NONE /\
  fqsf_decide F [2;3] [2] (λx. if x = 2 then SOME T else NONE) F = SOME T /\
  fqsf_decide F [2] [2;7] (λx. if x = 7 then SOME T else NONE) T = SOME T /\
  ~fqsf_compatible T [] (K NONE) T
Proof EVAL_TAC
QED
