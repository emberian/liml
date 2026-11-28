Theory bufferedAuthorityHorizon
Ancestors bufferedAuthority interactionNet receiptExchange regraftGuard arithmetic pair list

(* The receiver chooses a non-renewable lifetime before the environment
   chooses a delay. Each successor tick is an operational cut change. Crossing
   expiry commits the same revocation as a consumed buffered policy input. *)
Definition bh_tick_def:
  bh_tick target lifetime (now,law) =
    (SUC now,if now = lifetime then ba_edit target F law else law)
End

Theorem bh_ticks_from_snapshot:
  !n. FUNPOW (bh_tick key limit) n (t,law) =
    (t+n,if t <= limit /\ limit < t+n then ba_edit key F law else law)
Proof
  Induct >- simp[FUNPOW] >>
  simp[FUNPOW_SUC,bh_tick_def] >> Cases_on `t+n = limit`
  >- (`~(t <= limit /\ limit < t+n) /\ (t <= limit /\ limit < t+SUC n)`
        by decide_tac >> simp[]) >>
  `(t <= limit /\ limit < t+SUC n) <=> (t <= limit /\ limit < t+n)`
    by decide_tac >>
  simp[]
QED

Triviality bh_disabled:
  ~ba_paid r c owr (ba_edit j.object_key F law) st j
Proof
  simp[ba_paid_def,bx_enabled_def,ba_grants_def,ba_edit_def,admit_regraft_iff] >>
  Cases_on `law j.object_key` >> simp[set_policy_def]
QED

Definition bh_check_def:
  bh_check r c owr law st j lifetime delay =
    ba_paid r c owr (SND (FUNPOW (bh_tick j.object_key lifetime) delay (0,law))) st j
End

Theorem bh_check_at_any_delay:
  bh_check r c owr law st j b n <=>
    n <= b /\ ba_paid r c owr law st j
Proof
  simp[bh_check_def,bh_ticks_from_snapshot] >>
  Cases_on `b < n` >> simp[bh_disabled] >> decide_tac
QED

(* A family of prefix adapters has to retain its root commitment when
   restricted by one observation. This is the discrete head condition of
   the indexed polynomial tower. *)
Theorem bh_no_compatible_prefixes:
  ~?pin. (!n. pin (SUC n) = pin n) /\
         (!n. bh_check r c owr law st j (pin n) n)
Proof
  strip_tac >>
  `!n. pin n = pin 0` by (Induct >> simp[]) >>
  `bh_check r c owr law st j (pin (SUC (pin 0))) (SUC (pin 0))` by metis_tac[] >>
  fs[bh_check_at_any_delay] >> metis_tac[arithmeticTheory.NOT_SUC_LESS_EQ]
QED

Theorem bh_every_horizon_no_strategy:
  ba_paid r c owr law st j ==>
  (!h. ?b. !n. n <= h ==> bh_check r c owr law st j b n) /\
  ~(?b. !n. bh_check r c owr law st j b n)
Proof
  simp[bh_check_at_any_delay] >> strip_tac >> conj_tac
  >- (gen_tac >> qexists_tac `h` >> simp[]) >>
  metis_tac[arithmeticTheory.NOT_SUC_LESS_EQ]
QED

(* The gate is inhabited by the same checked job that supplies the buffered
   scheduler counterexample. Attempting it after waiting returns the full
   proof-bearing success or a denial stamped with the actual new epoch. *)
Theorem bh_warrant_actuation:
  let j = bx_sample 11 23 []; owner = K (1n,2n); initial = K (6n,T);
      scopes = (λq:bx_job. (q.scope,q.cases));
      current = SND (FUNPOW (bh_tick 11 b) n (0,initial))
  in ba_step (K T) scopes owner recv (current,bx_empty) (BATry j) =
     if n <= b then
       ((current,bx_store j bx_empty),[BAResult j (6,T) (SOME ((0,0),[]))])
     else ((current,bx_empty),[BAResult j (7,F) NONE])
Proof
  simp[bh_ticks_from_snapshot,ba_step_def] >>
  Cases_on `b < n` >> gvs[arithmeticTheory.NOT_LESS,ba_write_def,ba_ack_def] >>
  EVAL_TAC >> decide_tac
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "bufferedAuthorityHorizon");
