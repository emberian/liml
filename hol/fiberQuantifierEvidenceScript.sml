Theory fiberQuantifierEvidence
Ancestors receiptRepairAntichain list pred_set option

(* T absorbs existential quantification and F absorbs universal quantification.
   The predicate is indexed by member ID. Repeated list occurrences therefore
   consult the same reading, including when the reading has yet to arrive. *)
Definition fqev_eval_def:
  fqev_eval a (xs:num list) (v:num -> bool) =
    if EXISTS (λx. v x = a) xs then a else ~a
End

Definition fqev_decide_def:
  fqev_decide a (xs:num list) (p:num -> bool option) =
    if EXISTS (λx. p x = SOME a) xs then SOME a
    else if EVERY (λx. p x = SOME (~a)) xs then SOME (~a)
    else NONE
End

Definition fqev_extends_def:
  fqev_extends (p:num -> bool option) v <=>
    !x b. p x = SOME b ==> v x = b
End

Definition fqev_fill_def:
  fqev_fill d (p:num -> bool option) x = case p x of NONE => d | SOME b => b
End

Theorem fqev_fill_extends:
  fqev_extends p (fqev_fill d p)
Proof simp[fqev_extends_def,fqev_fill_def] >> rw[] >> simp[]
QED

Theorem fqev_boolean_quantifiers:
  fqev_eval T xs v = EXISTS v xs /\ fqev_eval F xs v = EVERY v xs
Proof simp[fqev_eval_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem fqev_eval_absorb:
  fqev_eval a xs v = a <=> ?x. MEM x xs /\ v x = a
Proof simp[fqev_eval_def,EXISTS_MEM] >> rw[] >> metis_tac[]
QED

Theorem fqev_eval_neutral:
  fqev_eval a xs v = ~a <=> !x. MEM x xs ==> v x = ~a
Proof simp[fqev_eval_def,EXISTS_MEM] >> rw[] >> metis_tac[]
QED

Theorem fqev_absorb:
  fqev_decide a xs p = SOME a <=> ?x. MEM x xs /\ p x = SOME a
Proof simp[fqev_decide_def,EXISTS_MEM,EVERY_MEM] >> rw[] >> metis_tac[]
QED

Theorem fqev_neutral:
  fqev_decide a xs p = SOME (~a) <=> !x. MEM x xs ==> p x = SOME (~a)
Proof
  Cases_on `a` >> simp[fqev_decide_def,EXISTS_MEM,EVERY_MEM] >> rw[] >> qexists_tac `x` >> simp[]
QED

Theorem fqev_fill_absorb:
  fqev_fill (~a) p x = a <=> p x = SOME a
Proof Cases_on `p x` >> Cases_on `a` >> simp[fqev_fill_def]
QED

Theorem fqev_fill_neutral:
  fqev_fill a p x = ~a <=> p x = SOME (~a)
Proof Cases_on `p x` >> Cases_on `a` >> simp[fqev_fill_def]
QED

Theorem fqev_extrema:
  (fqev_eval a xs (fqev_fill (~a) p) = a <=> fqev_decide a xs p = SOME a) /\
  (fqev_eval a xs (fqev_fill a p) = ~a <=> fqev_decide a xs p = SOME (~a))
Proof simp[fqev_eval_absorb,fqev_eval_neutral,fqev_fill_absorb,fqev_fill_neutral,fqev_absorb,fqev_neutral]
QED

Theorem fqev_sound:
  fqev_decide a xs p = SOME b /\ fqev_extends p v ==> fqev_eval a xs v = b
Proof
  Cases_on `b = a`
  >- (gvs[fqev_absorb,fqev_eval_absorb,fqev_extends_def] >> metis_tac[]) >>
  `b = ~a` by metis_tac[BOOL_CASES_AX] >>
  gvs[fqev_neutral,fqev_eval_neutral,fqev_extends_def] >> metis_tac[]
QED

Theorem fqev_exact:
  fqev_decide a xs p = SOME b <=> !v. fqev_extends p v ==> fqev_eval a xs v = b
Proof
  eq_tac >- metis_tac[fqev_sound] >> strip_tac >>
  Cases_on `b = a`
  >- (pop_assum SUBST_ALL_TAC >>
      first_x_assum (qspec_then `fqev_fill (~a) p` mp_tac) >>
      simp[fqev_fill_extends,CONJUNCT1 fqev_extrema]) >>
  `b = ~a` by metis_tac[BOOL_CASES_AX] >> pop_assum SUBST_ALL_TAC >>
  first_x_assum (qspec_then `fqev_fill a p` mp_tac) >>
  simp[fqev_fill_extends,CONJUNCT2 fqev_extrema]
QED

Triviality fqev_none:
  (z:bool option) = NONE <=> z <> SOME a /\ z <> SOME (~a)
Proof Cases_on `z` >> Cases_on `a` >> simp[]
QED

Theorem fqev_unknown:
  fqev_decide a xs p = NONE <=>
    fqev_eval a xs (fqev_fill a p) = a /\ fqev_eval a xs (fqev_fill (~a) p) = ~a
Proof
  mp_tac (Q.INST [`z` |-> `fqev_decide a xs p`, `a` |-> `a`] fqev_none) >>
  rewrite_tac[GSYM (CONJUNCT1 fqev_extrema),GSYM (CONJUNCT2 fqev_extrema)] >>
  Cases_on `a` >> simp[] >> metis_tac[]
QED

(* Masking makes support constructive. A bank only reveals observations for
   the named members it pays for. An occurrence of an unknown or contrary
   neutral obligation has no paying receipt for the requested neutral result. *)
Definition fqev_mask_def:
  fqev_mask (s:num set) p x = if x IN s then p x else NONE
End

Definition fqev_plan_def:
  fqev_plan a (xs:num list) p b =
    if b = a then [FILTER (λx. p x = SOME a) xs]
    else MAP (λx. if p x = SOME (~a) then [x] else []) xs
End

Theorem fqev_plan_absorb:
  rrp_funds (fqev_plan a xs p a) s <=> ?x. MEM x xs /\ p x = SOME a /\ x IN s
Proof simp[fqev_plan_def,rrp_funds_def,MEM_FILTER] >> metis_tac[]
QED

Theorem fqev_plan_neutral:
  rrp_funds (fqev_plan a xs p (~a)) s <=>
    !x. MEM x xs ==> p x = SOME (~a) /\ x IN s
Proof
  `!q x. (?t. MEM t (if q then [x] else []) /\ t IN s) <=> q /\ x IN s`
    by (Cases >> simp[]) >>
  Cases_on `a` >> simp[fqev_plan_def,rrp_funds_def,MEM_MAP,PULL_EXISTS]
QED

Triviality fqev_mask_read:
  fqev_mask s p x = SOME b <=> p x = SOME b /\ x IN s
Proof Cases_on `x IN s` >> simp[fqev_mask_def]
QED

Theorem fqev_funds_exact:
  rrp_funds (fqev_plan a xs p b) s <=> fqev_decide a xs (fqev_mask s p) = SOME b
Proof
  Cases_on `b = a`
  >- (pop_assum SUBST_ALL_TAC >> simp[fqev_plan_absorb,fqev_absorb,fqev_mask_read]) >>
  `b = ~a` by metis_tac[BOOL_CASES_AX] >>
  pop_assum SUBST_ALL_TAC >> simp[fqev_plan_neutral,fqev_neutral,fqev_mask_read]
QED

Theorem fqev_min_supports:
  (?bank. MEM bank (rrp_banks (fqev_plan a xs p b)) /\ set bank = s) <=>
    fqev_decide a xs (fqev_mask s p) = SOME b /\
    !u. u PSUBSET s ==> fqev_decide a xs (fqev_mask u p) <> SOME b
Proof rewrite_tac[rrp_banks_exact,fqev_funds_exact]
QED

Theorem fqev_min_absorb:
  (?bank. MEM bank (rrp_banks (fqev_plan a xs p a)) /\ set bank = s) <=>
    ?x. MEM x xs /\ p x = SOME a /\ s = {x}
Proof
  rewrite_tac[rrp_banks_exact,fqev_plan_absorb] >> eq_tac >> strip_tac
  >- (qexists_tac `x` >> simp[] >>
      `{x} SUBSET s` by simp[] >>
      `~({x} PSUBSET s)` by metis_tac[IN_SING] >> metis_tac[PSUBSET_DEF]) >>
  gvs[PSUBSET_SING] >> metis_tac[IN_SING,NOT_IN_EMPTY]
QED

Theorem fqev_min_neutral:
  (?bank. MEM bank (rrp_banks (fqev_plan a xs p (~a))) /\ set bank = s) <=>
    (!x. MEM x xs ==> p x = SOME (~a)) /\ s = set xs
Proof
  rewrite_tac[rrp_banks_exact,fqev_plan_neutral] >>
  simp[PSUBSET_DEF,SUBSET_DEF] >> metis_tac[EXTENSION]
QED

Definition fqev_join_def:
  fqev_join a left right =
    if left = SOME a \/ right = SOME a then SOME a
    else if left = SOME (~a) /\ right = SOME (~a) then SOME (~a)
    else NONE
End

Triviality fqev_merge_tests:
  !a l r u v. (if l \/ r then SOME a else if u /\ v then SOME (~a) else NONE) =
    fqev_join a (if l then SOME a else if u then SOME (~a) else NONE)
                (if r then SOME a else if v then SOME (~a) else NONE)
Proof Cases >> Cases >> Cases >> Cases >> Cases >> simp[fqev_join_def]
QED

(* Adding members to the fiber has a direct computation rule for existing
   evidence. An absorbing reading survives regardless of the new suffix.
   After a neutral prefix, future obligations are exactly those of the suffix. *)
Theorem fqev_append:
  fqev_decide a (xs ++ ys) p = fqev_join a (fqev_decide a xs p) (fqev_decide a ys p)
Proof
  rewrite_tac[fqev_decide_def,EXISTS_APPEND,EVERY_APPEND] >>
  irule fqev_merge_tests
QED

Triviality fqev_join_units:
  !a z. fqev_join a (SOME a) z = SOME a /\ fqev_join a (SOME (~a)) z = z
Proof Cases >> Cases >> simp[fqev_join_def] >> rw[] >> fs[]
QED

Theorem fqev_growth:
  (fqev_decide a xs p = SOME a ==> fqev_decide a (xs ++ ys) p = SOME a) /\
  (fqev_decide a xs p = SOME (~a) ==> fqev_decide a (xs ++ ys) p = fqev_decide a ys p)
Proof
  rewrite_tac[fqev_append] >> metis_tac[fqev_join_units]
QED

Theorem fqev_retained:
  (!x d. MEM x xs /\ p x = SOME d ==> q x = SOME d) /\
  fqev_decide a xs p = SOME b ==> fqev_decide a xs q = SOME b
Proof
  Cases_on `b = a`
  >- (pop_assum SUBST_ALL_TAC >> simp[fqev_absorb] >> metis_tac[]) >>
  `b = ~a` by metis_tac[BOOL_CASES_AX] >> pop_assum SUBST_ALL_TAC >>
  simp[fqev_neutral] >> metis_tac[]
QED
