Theory fiberQuantifierSummary
Ancestors fiberQuantifierEvidence fiberQuantifierSummaryFast list option pair

(* A past summary is usable here only after its owner has established it
   for this interpretation of the property. Its witness identity may be
   hidden. Each member name denotes the same Boolean in every admitted claim. *)
Datatype:
  fqg_claim = FQGClaim bool (num list) bool
End
Definition fqg_true_def:
  fqg_true v (FQGClaim a xs b) <=> fqev_eval a xs v = b
End
Definition fqg_set_def:
  fqg_set (xs:num list) (b:bool) p x = if MEM x xs then SOME b else p x
End
Definition fqg_free_def:
  fqg_free b (x:num) p <=> p x <> SOME (~b)
End
Triviality fqg_assigns:
  (EVERY (λx. fqg_free b x p) xs /\ fqev_extends (fqg_set xs b p) v) <=>
  fqev_extends p v /\ EVERY (λx. v x = b) xs
Proof
  simp[EVERY_MEM,fqg_set_def,fqg_free_def,fqev_extends_def,GSYM FORALL_AND_THM] >>
  AP_TERM_TAC >> simp[FUN_EQ_THM] >> gen_tac >> Cases_on `MEM x xs` >>
  Cases_on `p x` >> Cases_on `b` >> simp[] >> metis_tac[BOOL_CASES_AX]
QED
(* An absorbing old summary commits to one of its possible witnesses.
   A neutral result commits to the neutral value at every old member. *)
Definition fqg_assume_def:
  fqg_assume (FQGClaim a xs b) p =
    if b = a then MAP (λx. fqg_set [x] a p) (FILTER (λx. fqg_free a x p) xs)
    else if EVERY (λx. fqg_free (~a) x p) xs then [fqg_set xs (~a) p] else []
End
Triviality fqg_solo:
  fqg_free a x p /\ fqev_extends (fqg_set [x] a p) v <=> fqev_extends p v /\ v x = a
Proof mp_tac (Q.INST [`xs` |-> `[x]`,`b` |-> `a`] fqg_assigns) >> simp[]
QED
Triviality fqg_one_hit:
  (?q. MEM q (fqg_assume (FQGClaim a xs a) p) /\ fqev_extends q v) <=>
  fqev_extends p v /\ fqg_true v (FQGClaim a xs a)
Proof
  simp[fqg_assume_def,fqg_true_def,fqev_eval_absorb,MEM_MAP,MEM_FILTER,PULL_EXISTS] >> metis_tac[fqg_solo]
QED
Triviality fqg_one_all:
  (?q. MEM q (fqg_assume (FQGClaim a xs (~a)) p) /\ fqev_extends q v) <=>
  fqev_extends p v /\ fqg_true v (FQGClaim a xs (~a))
Proof
  mp_tac (Q.INST [`b` |-> `~a`] fqg_assigns) >> Cases_on `EVERY (λx. fqg_free (~a) x p) xs` >>
  Cases_on `a` >> simp[fqg_assume_def,fqg_true_def,fqev_eval_neutral,EVERY_MEM,fqev_eval_def,EXISTS_MEM] >>
  metis_tac[BOOL_CASES_AX]
QED
Theorem fqg_one:
  (?q. MEM q (fqg_assume c p) /\ fqev_extends q v) <=> fqev_extends p v /\ fqg_true v c
Proof Cases_on `c` >> Cases_on `b0=b` >> gvs[fqg_one_hit] >>
  `b0 = ~b` by metis_tac[BOOL_CASES_AX] >> simp[fqg_one_all]
QED

(* Residual partial stores remain first-class: a later summary restricts
   holdings from each earlier branch. Successful branches admit exactly
   the global completions of all the archived assertions at once. *)
Definition fqg_ledger_def:
  fqg_ledger [] p = [p] /\
  fqg_ledger (c::cs) p = FLAT (MAP (fqg_ledger cs) (fqg_assume c p))
End
Definition fqg_ok_def:
  fqg_ok claims p v <=> fqev_extends p v /\ EVERY (fqg_true v) claims
End
Theorem fqg_ledger_exact:
  !claims p. (?q. MEM q (fqg_ledger claims p) /\ fqev_extends q v) <=> fqg_ok claims p v
Proof
  Induct >> simp[fqg_ledger_def,fqg_ok_def,MEM_FLAT,MEM_MAP] >>
  gen_tac >> fs[fqg_ok_def] >> metis_tac[fqg_one]
QED

(* Per surviving branch two total fills suffice, regardless of fiber size.
   The samples are functions. Membership of a Boolean output does not
   require comparing any two functions for equality. *)
Definition fqg_samples_def:
  fqg_samples a claims p =
    FLAT (MAP (λq. [fqev_fill a q;fqev_fill (~a) q]) (fqg_ledger claims p))
End
Triviality fqg_sample:
  MEM v (fqg_samples a claims p) <=>
    ?q. MEM q (fqg_ledger claims p) /\ (v = fqev_fill a q \/ v = fqev_fill (~a) q)
Proof simp[fqg_samples_def,MEM_FLAT,MEM_MAP,PULL_EXISTS]
QED
Theorem fqg_sample_sound:
  MEM v (fqg_samples a claims p) ==> fqg_ok claims p v
Proof simp[fqg_sample,GSYM fqg_ledger_exact] >> metis_tac[fqev_fill_extends]
QED
Triviality fqg_boolean_bounds:
  !a lo hi value:bool.
    (lo = a ==> value = a) /\ (hi = ~a ==> value = ~a) ==> hi = value \/ lo = value
Proof Cases >> Cases >> Cases >> Cases >> simp[]
QED
Triviality fqg_two_fills:
  fqev_extends q v ==>
    fqev_eval a xs (fqev_fill a q) = fqev_eval a xs v \/
    fqev_eval a xs (fqev_fill (~a) q) = fqev_eval a xs v
Proof
  strip_tac >> irule fqg_boolean_bounds >> qexists_tac `a` >>
  pure_rewrite_tac[CONJUNCT1 fqev_extrema,CONJUNCT2 fqev_extrema] >>
  conj_tac >> strip_tac >> irule fqev_sound >> qexists_tac `q` >> simp[]
QED
Theorem fqg_sample_complete:
  fqg_ok claims p v ==>
  ?u. MEM u (fqg_samples a claims p) /\ fqev_eval a xs u = fqev_eval a xs v
Proof simp[GSYM fqg_ledger_exact,fqg_sample] >> metis_tac[fqg_two_fills]
QED
Definition fqg_find_def:
  fqg_find a xs claims p b = FIND (λu. fqev_eval a xs u = b) (fqg_samples a claims p)
End
Triviality fqg_find_mem:
  !vs. (!v. FIND pred vs = SOME v ==> MEM v vs /\ pred v) /\
       (IS_SOME (FIND pred vs) <=> ?v. MEM v vs /\ pred v)
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Theorem fqg_find_sound:
  fqg_find a xs claims p b = SOME v ==> fqg_ok claims p v /\ fqev_eval a xs v = b
Proof
  mp_tac (Q.SPEC `v` (CONJUNCT1 (Q.ISPECL [`λu:num->bool. fqev_eval a xs u = b`,
    `fqg_samples a claims p`] (Q.GEN `pred` fqg_find_mem)))) >>
  simp[fqg_find_def] >> metis_tac[fqg_sample_sound]
QED
Theorem fqg_find_exact:
  IS_SOME (fqg_find a xs claims p b) <=> ?v. fqg_ok claims p v /\ fqev_eval a xs v = b
Proof simp[fqg_find_def,fqg_find_mem] >> metis_tac[fqg_sample_complete,fqg_sample_sound]
QED
Datatype: fqg_result = FQGConflict | FQGOpen | FQGFixed bool
End
Definition fqg_decide_def:
  fqg_decide a xs claims p =
    if IS_SOME (fqg_find a xs claims p T) then
      if IS_SOME (fqg_find a xs claims p F) then FQGOpen else FQGFixed T
    else if IS_SOME (fqg_find a xs claims p F) then FQGFixed F else FQGConflict
End
Triviality fqg_answer_bits:
  (fqg_decide a xs claims p = FQGConflict <=> ~IS_SOME (fqg_find a xs claims p T) /\ ~IS_SOME (fqg_find a xs claims p F)) /\
  (fqg_decide a xs claims p = FQGFixed b <=> IS_SOME (fqg_find a xs claims p b) /\ ~IS_SOME (fqg_find a xs claims p (~b))) /\
  (fqg_decide a xs claims p = FQGOpen <=> IS_SOME (fqg_find a xs claims p T) /\ IS_SOME (fqg_find a xs claims p F))
Proof
  Cases_on `b` >> Cases_on `fqg_find a xs claims p T` >>
  Cases_on `fqg_find a xs claims p F` >> simp[fqg_decide_def]
QED
Theorem fqg_classification:
  (fqg_decide a xs claims p = FQGConflict <=> ~?v. fqg_ok claims p v) /\
  (fqg_decide a xs claims p = FQGFixed b <=>
    (?v. fqg_ok claims p v) /\ !v. fqg_ok claims p v ==> fqev_eval a xs v = b) /\
  (fqg_decide a xs claims p = FQGOpen <=>
    ?t f. fqg_find a xs claims p T = SOME t /\ fqg_find a xs claims p F = SOME f)
Proof
  pure_rewrite_tac [fqg_answer_bits] >> rpt conj_tac
  >- (pure_rewrite_tac[fqg_find_exact] >> metis_tac[BOOL_CASES_AX])
  >- (pure_rewrite_tac[fqg_find_exact] >> Cases_on `b` >> simp[] >> metis_tac[]) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED
Triviality fqg_single_conflict:
  fqg_decide a xs [FQGClaim a old prior] p = FQGConflict <=> ~fqsf_compatible a old p prior
Proof simp[fqg_classification,fqg_ok_def,fqg_true_def,fqsf_compatible_exact]
QED
Triviality fqg_single_fixed:
  fqsf_compatible a old p prior ==>
  (fqg_decide a xs [FQGClaim a old prior] p = FQGFixed b <=> fqsf_decide a old xs p prior = SOME b)
Proof
  pure_rewrite_tac[fqsf_compatible_exact] >>
  disch_then (fn th => assume_tac th >> assume_tac (MATCH_MP (Q.INST [`new` |-> `xs`] fqsf_exact) th)) >>
  simp[fqg_classification,fqg_ok_def,fqg_true_def]
QED
Triviality fqg_recover:
  !r z. r <> FQGConflict /\ (!b. (r = FQGFixed b <=> z = SOME b)) ==>
    r = case z of NONE => FQGOpen | SOME b => FQGFixed b
Proof Cases >> Cases >> simp[] >> metis_tac[]
QED
Theorem fqg_single_fast:
  fqg_decide a xs [FQGClaim a old prior] p =
    if fqsf_compatible a old p prior then
      case fqsf_decide a old xs p prior of NONE => FQGOpen | SOME b => FQGFixed b
    else FQGConflict
Proof
  Cases_on `fqsf_compatible a old p prior` >> simp[fqg_single_conflict] >>
  irule fqg_recover >> simp[fqg_single_conflict,fqg_single_fixed]
QED
(* The old existential hides which of 1 and 2 worked. Learning only that
   removed member 2 fails forces surviving member 1 to work. An additional
   incompatible summary gives a conflict even if every direct input is unknown. *)
Definition fqg_demo_def:
  fqg_demo x = if x = 2n then SOME F else NONE
End
Theorem fqg_hidden_witness:
  fqg_decide T [1;3] [FQGClaim T [1;2] T] fqg_demo = FQGFixed T /\
  fqev_decide T [1;3] fqg_demo = NONE /\
  fqg_decide T [] [FQGClaim T [] T] (K NONE) = FQGConflict /\
  fqg_decide F [] [] (K NONE) = FQGFixed T /\
  fqg_decide T [1;3] [FQGClaim T [1;2] T;FQGClaim F [1] F;FQGClaim T [2] F] (K NONE) = FQGConflict /\
  fqg_decide T [1;3] [FQGClaim T [1;2] T] (K NONE) = FQGOpen
Proof EVAL_TAC
QED
