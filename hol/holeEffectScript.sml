Theory holeEffect
Ancestors regraftGuard list rich_list arithmetic pair option

(* An oracle at depth n either certifies agreement with the seed's first n
   intents or returns an actual compatible completion that disagrees. The
   seed is admissible; its finite length bounds prefix search even when the
   family of completions and the lengths of their other traces are unbounded. *)
Definition he_oracle_def:
  he_oracle possible intents seed test <=>
    !n. n <= LENGTH (intents seed) ==>
      (test n = NONE <=>
         !w. possible w ==> TAKE n (intents w) = TAKE n (intents seed)) /\
      (!w. test n = SOME w ==> possible w /\ TAKE n (intents w) <> TAKE n (intents seed))
End

Definition he_depth_def:
  he_depth test 0 = 0 /\
  he_depth test (SUC n) = if test (SUC n) = NONE then SUC n else he_depth test n
End

Definition he_prefix_def:
  he_prefix test seedTrace = TAKE (he_depth test (LENGTH seedTrace)) seedTrace
End

Theorem he_depth_spec:
  !n. he_depth test n <= n /\
    (he_depth test n = 0 \/ test (he_depth test n) = NONE) /\
    !k. k <= n /\ test k = NONE ==> k <= he_depth test n
Proof
  Induct >- simp[he_depth_def] >> Cases_on `test (SUC n) = NONE` >> simp[he_depth_def] >> fs[] >>
  rpt strip_tac >> Cases_on `k = SUC n` >> gvs[] >>
  `k <= n` by decide_tac >> metis_tac[]
QED

Triviality he_same_take:
  n <= LENGTH xs /\ TAKE n ys = TAKE n xs ==> ys = TAKE n xs ++ DROP n ys
Proof metis_tac[TAKE_DROP]
QED

Theorem he_factor:
  he_oracle possible intents seed test /\ possible w ==>
  let n = he_depth test (LENGTH (intents seed)) in
    intents w = he_prefix test (intents seed) ++ DROP n (intents w)
Proof
  simp[LET_THM,he_prefix_def] >> strip_tac >>
  Cases_on `he_depth test (LENGTH (intents seed)) = 0` >> fs[he_oracle_def] >>
  metis_tac[he_depth_spec,he_same_take]
QED

(* Every other prefix that can be issued independently of filling the holes
   factors through this one, including when the seed stops first. *)
Theorem he_greatest:
  he_oracle possible intents seed test /\ possible seed /\
  (!w. possible w ==> ?rest. intents w = proposed ++ rest) ==>
  ?rest. he_prefix test (intents seed) = proposed ++ rest
Proof
  strip_tac >>
  `?suffix. intents seed = proposed ++ suffix` by metis_tac[] >>
  `LENGTH proposed <= LENGTH (intents seed)` by simp[] >>
  `!w. possible w ==> TAKE (LENGTH proposed) (intents w) = proposed`
    by (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[TAKE_APPEND1]) >>
  `test (LENGTH proposed) = NONE` by metis_tac[he_oracle_def] >>
  `LENGTH proposed <= he_depth test (LENGTH (intents seed))` by metis_tac[he_depth_spec] >>
  `he_depth test (LENGTH (intents seed)) <= LENGTH (intents seed)` by metis_tac[he_depth_spec] >>
  `TAKE (LENGTH proposed) (he_prefix test (intents seed)) = proposed`
    by metis_tac[he_prefix_def,TAKE_TAKE] >>
  metis_tac[TAKE_DROP]
QED

Definition he_next_def:
  he_next n xs = case DROP n xs of [] => NONE | h::t => SOME h
End

Triviality he_next_difference:
  TAKE n xs = TAKE n ys /\ TAKE (SUC n) xs <> TAKE (SUC n) ys ==>
  he_next n xs <> he_next n ys
Proof
  simp[TAKE_SUC,he_next_def] >> Cases_on `DROP n xs` >> Cases_on `DROP n ys` >> simp[]
QED

(* A returned word is a constructive certificate of the very first unsafe
   issue. An exhausted alternative is distinguished from a different next
   intent by the option-valued observation. *)
Theorem he_divergence:
  he_oracle possible intents seed test /\ possible seed /\
  k = he_depth test (LENGTH (intents seed)) /\ k < LENGTH (intents seed) ==>
  ?w. test (SUC k) = SOME w /\ possible w /\
      TAKE k (intents w) = TAKE k (intents seed) /\
      he_next k (intents w) <> he_next k (intents seed)
Proof
  strip_tac >>
  `SUC k <= LENGTH (intents seed)` by decide_tac >>
  qspecl_then [`test`,`LENGTH (intents seed)`] strip_assume_tac (Q.GEN `test` he_depth_spec) >>
  qpat_x_assum `k = he_depth _ _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [SYM th])) >>
  `test (SUC k) <> NONE` by (strip_tac >>
    qpat_x_assum `!j. j <= _ /\ _ ==> _` (qspec_then `SUC k` mp_tac) >> simp[]) >>
  Cases_on `test (SUC k)` >> simp[] >>
  fs[he_oracle_def] >>
  qpat_x_assum `!n. n <= _ ==> _` (fn th => map_every assume_tac [Q.SPEC `SUC k` th,Q.SPEC `k` th]) >>
  gvs[] >> irule he_next_difference >> simp[]
QED

Theorem he_execution:
  he_oracle possible intents seed test /\ possible w ==>
  FOLDL advance start (intents w) =
    FOLDL advance (FOLDL advance start (he_prefix test (intents seed)))
      (DROP (he_depth test (LENGTH (intents seed))) (intents w))
Proof
  strip_tac >> drule_all he_factor >> simp[LET_THM] >>
  metis_tac[FOLDL_APPEND]
QED

Datatype:
  he_intent = HEWrite (num list) num 'a
End

(* The execution samples the custodian's authority, readiness and object
   version on each attempted write. Sampling advances even on refusal.
   sample may depend on the current target as well as the issue number. *)
Definition he_guard_step_def:
  he_guard_step sample (i,state) (HEWrite stamp expected value) =
    let (current,active,ready) = sample i state stamp in
      (SUC i,regraft_step stamp current expected active ready value state)
End

Theorem he_attempt_exact:
  sample i (version,old,archive) stamp = (current,active,ready) ==>
  ((SND (he_guard_step sample (i,version,old,archive) (HEWrite stamp expected value)) <>
    (version,old,archive)) <=>
    regraft_decision stamp current expected version active ready = 0)
Proof simp[he_guard_step_def,change_exactly_on_admission]
QED

Theorem he_revoked_at_issue:
  FOLDL (he_guard_step sample) initial prefix = (i,version,old,archive) /\
  sample i (version,old,archive) [w;a;k;e] =
    ([w;a;k;FST (run_policy (F::edits) (e,wasActive))],
      SND (run_policy (F::edits) (e,wasActive)),ready) ==>
  FOLDL (he_guard_step sample) initial
    (prefix ++ [HEWrite [w;a;k;e] expected replacement]) = (SUC i,version,old,archive)
Proof simp[FOLDL_APPEND,he_guard_step_def,LET_THM,
  SIMP_RULE bool_ss [LET_THM] revoked_regraft_keeps_target]
QED

(* Filling further holes shrinks the compatible worlds. The receiving vat
   may use any seed still compatible with the new facts. Previously forced
   intents remain an initial segment, and only the new suffix becomes issuable. *)
Theorem he_refine:
  he_oracle possible intents seed test /\
  he_oracle refined intents chosen nextTest /\ refined chosen /\
  (!w. refined w ==> possible w) ==>
  ?fresh. he_prefix nextTest (intents chosen) = he_prefix test (intents seed) ++ fresh
Proof
  strip_tac >> irule he_greatest >>
  qexists_tac `refined` >> simp[] >>
  metis_tac[SIMP_RULE bool_ss [LET_THM] he_factor]
QED

(* A symbolic classifier can exhibit two completions without using the
   current seed as either witness. Convert such certificates into the search
   oracle by comparing just the first witness with the seed. *)
Datatype:
  he_probe = HEUniform | HESeparate 'w 'w
End

Definition he_from_probes_def:
  he_from_probes intents seed probes n =
    case probes n of HEUniform => NONE | HESeparate x y =>
      SOME (if TAKE n (intents x) = TAKE n (intents seed) then y else x)
End

Theorem he_classified_oracle:
  possible seed /\
  (!n. n <= LENGTH (intents seed) ==>
    case probes n of
      HEUniform => !w z. possible w /\ possible z ==> TAKE n (intents w) = TAKE n (intents z)
    | HESeparate x y => possible x /\ possible y /\ TAKE n (intents x) <> TAKE n (intents y)) ==>
  he_oracle possible intents seed (he_from_probes intents seed probes)
Proof
  strip_tac >> simp[he_oracle_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >> Cases_on `probes n` >>
  simp[he_from_probes_def] >> rw[] >> metis_tac[]
QED
