Theory derivedQueryFixedPoint
Ancestors
  derivedQueryRepair frontierReplay frontierObservation frontierContinuity
  list option pair pred_set arithmetic

(* An extension of a partial cut may provide more answers. Every existing
   answer, including the explicit provenance returned by a method, stays
   fixed. Revocation instead requires the ordinary cross-cut repair. *)
Definition dq_continuous_def:
  dq_continuous f <=>
    (!d e. afc_le d e ==> afc_le (f d) (f e)) /\
    !C q a. afc_directed C ==>
      (f (afc_union C) q = SOME a <=> ?d. C d /\ f d q = SOME a)
End

Theorem dq_certified_continuous:
  !step entry observes f.
  (!d q a. f d q = SOME a <=>
     ?t u. af_run (step q) d (entry q) t u /\ observes q t u a) ==>
  dq_continuous f
Proof
  rpt gen_tac >> strip_tac >> rw[dq_continuous_def]
  >- (rw[afc_le_def] >> metis_tac[afc_run_mono]) >>
  metis_tac[afc_run_limit]
QED

Theorem dq_repaired_continuous:
  (!q. dq_links (step q) (entry q) (cache q)) ==>
    dq_continuous (dq_layer step entry project budget cache)
Proof
  strip_tac >>
  qspecl_then [`step`,`entry`,
    `λq t u y. ?v. step q u = INL v /\ LENGTH t <= budget q /\ project q t v = y`,
    `dq_layer step entry project budget cache`] irule dq_certified_continuous >>
  simp[dq_layer_observation,fo_terminal_run] >> metis_tac[]
QED

Definition dq_image_def:
  dq_image f C x <=> ?d. C d /\ f d = x
End

Theorem dq_image_directed:
  dq_continuous f /\ afc_directed C ==> afc_directed (dq_image f C)
Proof
  simp[dq_continuous_def,dq_image_def,afc_directed_def] >> metis_tac[]
QED

Triviality dq_ext:
  (!k a. d k = SOME a <=> e k = SOME a) ==> d = e
Proof
  strip_tac >> rw[FUN_EQ_THM] >> Cases_on `d x` >> Cases_on `e x` >>
  metis_tac[optionTheory.NOT_NONE_SOME,optionTheory.SOME_11]
QED

Theorem dq_image_join:
  dq_continuous f /\ afc_directed C ==>
    afc_union (dq_image f C) = f (afc_union C)
Proof
  strip_tac >> irule dq_ext >>
  `afc_directed (dq_image f C)` by metis_tac[dq_image_directed] >>
  fs[dq_continuous_def] >> simp[afc_union_value,afc_value_def,dq_image_def] >>
  metis_tac[]
QED

Theorem dq_composite_continuous:
  dq_continuous f /\ dq_continuous g ==> dq_continuous (g o f)
Proof
  strip_tac >>
  rw[dq_continuous_def] >- metis_tac[dq_continuous_def] >>
  `afc_directed (dq_image f C) /\ afc_union (dq_image f C) = f (afc_union C)`
    by metis_tac[dq_image_directed,dq_image_join] >>
  `g (afc_union (dq_image f C)) q = SOME a <=>
   ?m. dq_image f C m /\ g m q = SOME a` by metis_tac[dq_continuous_def] >>
  fs[dq_image_def] >> metis_tac[]
QED

(* All mutually recursive names live in one environment; a not-yet
   established query initially has no answer. A memoized finite DAG can
   materialize a particular finite unfolding. *)
Definition dq_stage_def:
  dq_stage f 0 = (λq. NONE) /\
  dq_stage f (SUC n) = f (dq_stage f n)
End

Definition dq_stages_def:
  dq_stages f d <=> ?n. d = dq_stage f n
End

Definition dq_fix_def:
  dq_fix f = afc_union (dq_stages f)
End

Theorem dq_stage_le:
  dq_continuous f ==> !n. afc_le (dq_stage f n) (dq_stage f (SUC n))
Proof
  strip_tac >> Induct >- simp[dq_stage_def,afc_le_def] >>
  fs[dq_continuous_def] >> metis_tac[dq_stage_def]
QED

Triviality dq_chain_le:
  dq_continuous f ==> !n k. afc_le (dq_stage f n) (dq_stage f (n+k))
Proof
  strip_tac >> gen_tac >> Induct >- simp[afc_le_def] >>
  simp[ADD_CLAUSES] >> irule afc_le_trans >>
  qexists_tac `dq_stage f (n+k)` >> simp[dq_stage_le]
QED

Theorem dq_stages_directed:
  dq_continuous f ==> afc_directed (dq_stages f)
Proof
  strip_tac >> rw[afc_directed_def,dq_stages_def] >>
  qexists_tac `dq_stage f (n+n')` >> simp[] >>
  conj_tac >- metis_tac[] >> conj_tac >>
  FIRST [irule dq_chain_le >> simp[],
         once_rewrite_tac[ADD_COMM] >> irule dq_chain_le >> simp[]]
QED

Theorem dq_finite_unfolding:
  dq_continuous f ==> (dq_fix f q = SOME a <=> ?n. dq_stage f n q = SOME a)
Proof
  strip_tac >> `afc_directed (dq_stages f)` by metis_tac[dq_stages_directed] >>
  simp[dq_fix_def,afc_union_value,afc_value_def,dq_stages_def] >> metis_tac[]
QED

Theorem dq_fix_equation:
  dq_continuous f ==> f (dq_fix f) = dq_fix f
Proof
  strip_tac >> irule dq_ext >> rpt gen_tac >>
  `afc_directed (dq_stages f)` by metis_tac[dq_stages_directed] >>
  `f (dq_fix f) k = SOME a <=> ?d. dq_stages f d /\ f d k = SOME a`
    by metis_tac[dq_continuous_def,dq_fix_def] >>
  simp[dq_finite_unfolding] >> fs[dq_stages_def] >> eq_tac
  >- (strip_tac >> gvs[] >> qexists_tac `SUC n` >> simp[dq_stage_def]) >>
  strip_tac >> Cases_on `n` >> gvs[dq_stage_def] >> metis_tac[]
QED

Theorem dq_least_prefixed:
  dq_continuous f /\ afc_le (f d) d ==> afc_le (dq_fix f) d
Proof
  strip_tac >>
  `!n. afc_le (dq_stage f n) d` by
   (Induct >- simp[dq_stage_def,afc_le_def] >>
    simp[dq_stage_def] >> metis_tac[dq_continuous_def,afc_le_trans]) >>
  simp[dq_fix_def,afc_lub,dq_stages_directed,dq_stages_def] >> metis_tac[]
QED

(* The first method has an external base proof. Each following method
   requires the predecessor's actual returned value at the previous
   unfolding. The same program has arbitrarily deep finite derivations. *)
Definition dq_counter_def:
  dq_counter (d:num -> num option) 0 = SOME 1 /\
  dq_counter d (SUC n) = OPTION_MAP SUC (d n)
End

Theorem dq_counter_continuous:
  dq_continuous dq_counter
Proof
  rw[dq_continuous_def]
  >- (rw[afc_le_def] >> Cases_on `q` >>
      fs[dq_counter_def,OPTION_MAP_EQ_SOME,afc_le_def] >> metis_tac[]) >>
  Cases_on `q` >> fs[dq_counter_def,OPTION_MAP_EQ_SOME,afc_union_value,afc_value_def] >>
  metis_tac[afc_directed_def]
QED

Theorem dq_counter_stage:
  !n k. dq_stage dq_counter n k = if k < n then SOME (SUC k) else NONE
Proof
  Induct >- simp[dq_stage_def] >>
  Cases >> simp[dq_stage_def,dq_counter_def] >> rw[]
QED

Theorem dq_counter_limit:
  (!k. dq_fix dq_counter k = SOME (SUC k)) /\
  !n. dq_stage dq_counter n n = NONE
Proof
  simp[dq_counter_continuous,dq_finite_unfolding,dq_counter_stage] >>
  rpt gen_tac >> qexists_tac `SUC k` >> simp[]
QED

(* A cycle with only a forwarding edge has many solutions. The least
   fixed point can return only a finitely grounded answer. *)
Theorem dq_ungrounded_cycle:
  dq_fix (λd. d) = (λq. NONE)
Proof
  irule dq_ext >> rpt gen_tac >>
  `dq_continuous (λd:'a -> 'b option. d)` by
    (rw[dq_continuous_def] >> simp[afc_union_value,afc_value_def]) >>
  `!n. dq_stage (λd:'a -> 'b option. d) n = (λq. NONE)` by
    (Induct >> simp[dq_stage_def]) >>
  simp[dq_finite_unfolding]
QED

(* Counting unanswered polls as positive evidence of absence would destroy
   monotonicity. A witnessed absent result can instead be an ordinary answer
   SOME NONE in an environment whose answer type is itself an option. *)
Theorem dq_silence_breaks_growth:
  ~dq_continuous (λ(d:unit -> unit option) k.
                    if d k = NONE then SOME () else NONE)
Proof
  rw[dq_continuous_def] >> disj1_tac >>
  qexistsl_tac [`λk. NONE`,`λk. SOME ()`] >> simp[afc_le_def]
QED

(* Source identities are observable in statement citations. Generating
   a genuinely new source at each unfolding can change established
   answers even if every numerical value is retained. *)
Definition dq_tagged_def:
  dq_tagged source db q = OPTION_MAP (λa. (source,a)) (db q)
End

Theorem dq_tagged_extension:
  afc_le (dq_tagged old d) (dq_tagged new e) <=>
    afc_le d e /\ (old = new \/ !q. d q = NONE)
Proof
  simp[afc_le_def,dq_tagged_def,OPTION_MAP_EQ_SOME] >>
  eq_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[optionTheory.option_nchotomy,optionTheory.NOT_NONE_SOME,PAIR_EQ]
QED
