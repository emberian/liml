Theory circleTransportClockMemory
Ancestors circleTransportQueryRegrade circleTransportOpenQuery circleTransportWarrant
          circleTransportClaimDescent circleTransportPeriods circleTransportObservation
          circleTransport observationJointDialogue gcd divides integer list arithmetic
Libs Cooper

(* A screenshot retains its public dialogue and may abbreviate an older
   private itinerary to a gap key. Both candidates start this future at
   the same receiving coordinate. *)
Definition ctm_key_def:
  ctm_key m gap = ctw_observation_key m (ctq_ticket gap)
End

Triviality ctm_value_ticket:
  ct_value (ctq_ticket z) = z
Proof metis_tac[ct_value_onto,ctq_ticket_value]
QED

Theorem ctm_key_iff:
  ctm_key m x = ctm_key m y <=> &m int_divides (x-y)
Proof simp[ctm_key_def,GSYM ctw_observation_key_iff,ct_observes_divisibility,ctm_value_ticket]
QED

Definition ctm_reader_def:
  ctm_reader source start gap methods past p =
    ctq_live source start (λz. methods past p (z + gap)) past p
End

Theorem ctm_periodic_future:
  ctm_key m a = ctm_key m b /\ (!past p. cto_period (methods past p) (&m)) ==>
  ojd_play asks menu (ctm_reader source start a methods) finish journal =
  ojd_play asks menu (ctm_reader source start b methods) finish journal
Proof
  simp[ctm_key_iff] >> strip_tac >>
  `!z:int. (z+a)-(z+b) = a-b` by (gen_tac >> Cooper.COOPER_TAC) >>
  `ctm_reader source start a methods = ctm_reader source start b methods` by
    (rw[FUN_EQ_THM,ctm_reader_def,ctq_live_def] >> irule cto_observe_multiple >>
     qexists_tac `&m` >> simp[]) >> simp[]
QED

Triviality ctm_funded_period:
  cto_period (ctq_funded fs r q m) (&m)
Proof
  rw[cto_period_def,ctq_funded_def,ctw_ground_claim_iff] >>
  `ctm_key m (x + &m) = ctm_key m x` by simp[ctm_key_iff,INT_ADD_SUB,INT_DIVIDES_REFL] >>
  fs[ctm_key_def]
QED

(* A single empty-path question at ground 0 suffices to separate private
   states. Its evidence is an ordinary RKnown fact in a singleton cut. *)
Theorem ctm_one_warrant:
  let fs = [(r,q,ctm_key m a)];
      methods = λpast p. ctq_funded fs r q m
  in
    ctm_reader source (CPos 0) a methods [] [] /\
    (ctm_reader source (CPos 0) b methods [] [] <=> ctm_key m a = ctm_key m b)
Proof
  simp[ctm_reader_def,ctq_live_def,ctq_cut_def,ct_act_identity,ct_value_def,
       ctq_funded_def,ctw_ground_claim_iff,ctm_key_def] >> metis_tac[]
QED

Theorem ctm_warrant_futures:
  ctm_key m a = ctm_key m b <=>
  !fs start asks menu.
    ojd_play asks menu (ctm_reader source start a (λpast p. ctq_funded fs r q m)) finish [] =
    ojd_play asks menu (ctm_reader source start b (λpast p. ctq_funded fs r q m)) finish []
Proof
  eq_tac >- (strip_tac >> rpt gen_tac >> irule ctm_periodic_future >>
             qexists_tac `m` >> simp[ctm_funded_period]) >>
  disch_then (qspecl_then [`[(r,q,ctm_key m a)]`,`CPos 0`,`[K (SOME [])]`,`K [[]]`] mp_tac) >>
  simp[ojd_play_def,ojd_cons_def,ctm_reader_def,ctq_live_def,ctq_cut_def,ct_act_identity,
       ct_value_def,ctq_funded_def,ctw_ground_claim_iff,ctm_key_def] >> metis_tac[]
QED

Triviality ctm_lcm_divides:
  &(lcm m k) int_divides z <=> &m int_divides z /\ &k int_divides z
Proof
  STRUCT_CASES_TAC (Q.SPEC `z` INT_NUM_CASES) >>
  simp[INT_DIVIDES_NEG,GSYM num_divides] >> metis_tac[LCM_DIVISORS,LCM_IS_LCM,DIVIDES_TRANS]
QED

(* m=0 is exact signed memory. A stride k describes which private
   differences can actually occur. Additional periodic demand n needs no
   new disclosure iff n divides their least common multiple. *)
Theorem ctm_increase_demand:
  (!x y. &k int_divides x /\ &k int_divides y /\ ctm_key m x = ctm_key m y ==>
         ctm_key n x = ctm_key n y) <=>
  divides n (lcm m k)
Proof
  simp[ctm_key_iff,num_divides] >> eq_tac
  >- (disch_then (qspecl_then [`&(lcm m k)`,`0:int`] mp_tac) >>
      simp[GSYM num_divides,LCM_DIVISORS,INT_DIVIDES_0]) >>
  rpt strip_tac >>
  `&k int_divides (x-y)` by metis_tac[INT_DIVIDES_LSUB] >>
  metis_tac[ctm_lcm_divides,INT_DIVIDES_TRANS]
QED

Theorem ctm_reachable_gaps:
  (?past : (ct_int list # 'a) list. ctg_gap F T past = z) <=> (2:int) int_divides z
Proof
  `!past. ctg_gap F T past = 2 * ct_value (ct_degree (FLAT (MAP FST past)))` by
    (simp[ctg_displacement,ctg_delta_def,cto_delta_def] >> gen_tac >> Cooper.COOPER_TAC) >>
  eq_tac >- (strip_tac >> metis_tac[INT_DIVIDES_MUL]) >>
  rw[INT_DIVIDES] >> qspec_then `m` strip_assume_tac cto_all_degrees >>
  qexists_tac `[(p,ARB)]` >> simp[INT_MUL_COMM]
QED

Theorem ctm_new_clock_queries:
  (!past future : (ct_int list # 'a) list.
     ctm_key m (ctg_gap F T past) = ctm_key m (ctg_gap F T future) ==>
     ctm_key n (ctg_gap F T past) = ctm_key n (ctg_gap F T future)) <=>
  divides n (lcm m 2)
Proof
  pure_rewrite_tac[GSYM ctm_increase_demand] >>
  `(2:int) = &2` by simp[] >> metis_tac[ctm_reachable_gaps]
QED

Theorem ctm_even_gaps_restore_six:
  !p q : (ct_int list # 'a) list.
    ctm_key 3 (ctg_gap F T p) = ctm_key 3 (ctg_gap F T q) ==>
    ctm_key 6 (ctg_gap F T p) = ctm_key 6 (ctg_gap F T q)
Proof rewrite_tac[ctm_new_clock_queries] >> EVAL_TAC
QED

Theorem ctm_four_exposes_paid_difference:
  let first = [] : (ct_int list # unit) list; other = [([CPos 3],())];
      a = ctg_gap F T first; b = ctg_gap F T other;
      methods = λpast p. ctq_funded [(7,9,0)] 7 9 4
  in
    ctm_key 3 a = ctm_key 3 b /\
    ctm_reader F (CPos 0) a methods [] [] /\ ~ctm_reader F (CPos 0) b methods [] []
Proof EVAL_TAC
QED

(* Decode a reachable even offset directly. For a positive old modulus,
   an odd residue can occur only when that modulus is odd. Adding the
   modulus then gives an even representative of the same class. *)
Definition ctm_even_rep_def:
  ctm_even_rep (m:num) (key:num) : int =
    if m=0 then ct_value (ctq_signed_key key)
    else if EVEN key then &key else &(key+m)
End

Triviality ctm_key_period:
  cto_period (ctm_key m) (&m)
Proof simp[cto_period_def,ctm_key_iff,INT_ADD_SUB,INT_DIVIDES_REFL]
QED

Triviality ctm_representative:
  m <> 0 ==> ctm_key m (&(ctm_key m z)) = ctm_key m z
Proof
  strip_tac >>
  `&m <> (0:int)` by simp[] >>
  `&(ctm_key m z) = z % &m` by simp[ctm_key_def,ctw_positive_observation_key,ctm_value_ticket] >>
  asm_simp_tac bool_ss [ctm_key_iff,ctw_divides_difference,INT_MOD_MOD]
QED

Theorem ctm_even_rep_same_key:
  ctm_key m (ctm_even_rep m (ctm_key m z)) = ctm_key m z
Proof
  Cases_on `m=0` >- simp[ctm_key_def,ctm_even_rep_def,ctq_exact_ticket,ctm_value_ticket] >>
  `!v. ctm_key m (v + &m) = ctm_key m v` by metis_tac[ctm_key_period,cto_period_def] >>
  Cases_on `EVEN (ctm_key m z)` >> asm_simp_tac bool_ss
    [ctm_even_rep_def,ctm_representative,GSYM INT_ADD]
QED

Triviality ctm_even_divides:
  EVEN k <=> (2:int) int_divides &k
Proof simp[EVEN_ALT,num_divides]
QED

Theorem ctm_even_rep_reachable:
  (2:int) int_divides z ==> 2 int_divides ctm_even_rep m (ctm_key m z)
Proof
  strip_tac >> Cases_on `m=0`
  >- simp[ctm_even_rep_def,ctm_key_def,ctq_exact_ticket,ctm_value_ticket] >>
  simp[ctm_even_rep_def] >> Cases_on `EVEN (ctm_key m z)` >> simp[GSYM ctm_even_divides,EVEN_ADD] >>
  spose_not_then strip_assume_tac >>
  `&m int_divides (&(ctm_key m z) - z)` by metis_tac[ctm_key_iff,ctm_representative] >>
  `2 int_divides (&(ctm_key m z) - z)` by metis_tac[INT_DIVIDES_TRANS,ctm_even_divides] >>
  metis_tac[ctm_even_divides,INT_DIVIDES_RSUB]
QED

Definition ctm_recover_def:
  ctm_recover old fresh key = ctm_key fresh (ctm_even_rep old key)
End

Theorem ctm_recover_complete:
  (!past : (ct_int list # 'a) list.
    ctm_recover m n (ctm_key m (ctg_gap F T past)) = ctm_key n (ctg_gap F T past)) <=>
  divides n (lcm m 2)
Proof
  eq_tac
  >- (strip_tac >>
      `!u : (ct_int list # 'a) list. !v : (ct_int list # 'a) list.
        ctm_key m (ctg_gap F T u) = ctm_key m (ctg_gap F T v) ==>
        ctm_key n (ctg_gap F T u) = ctm_key n (ctg_gap F T v)` by metis_tac[] >>
      metis_tac[ctm_new_clock_queries]) >>
  strip_tac >> gen_tac >>
  `(2:int) int_divides ctg_gap F T past` by metis_tac[ctm_reachable_gaps] >>
  mp_tac (Q.INST [`k` |-> `2`,`m` |-> `m`,`n` |-> `n`] ctm_increase_demand) >>
  simp[ctm_recover_def] >> metis_tac[ctm_even_rep_same_key,ctm_even_rep_reachable]
QED

(* For an unpaid new modulus the witness is always constructive: the
   empty itinerary and a single forward leg of half the least common
   multiple. Their gap keys coincide at the old cut and separate at the
   new one. *)
Triviality ctm_single_leg:
  ctg_gap F T [([CPos h],())] = &(h*2)
Proof
  simp[ctg_gap_def,ctg_delta_def,cto_delta_def,ct_degree_def,ct_add_value,ct_value_def] >>
  pure_rewrite_tac[GSYM INT_MUL] >> Cooper.COOPER_TAC
QED

Theorem ctm_separating_histories:
  ~divides n (lcm m 2) ==>
  let a = [] : (ct_int list # unit) list;
      b = [([CPos (lcm m 2 DIV 2)],())] in
    ctm_key m (ctg_gap F T a) = ctm_key m (ctg_gap F T b) /\
    ctm_key n (ctg_gap F T a) <> ctm_key n (ctg_gap F T b)
Proof
  strip_tac >>
  `divides 2 (lcm m 2)` by simp[LCM_DIVISORS] >>
  pop_assum (strip_assume_tac o REWRITE_RULE[divides_def]) >>
  `(lcm m 2 DIV 2)*2 = lcm m 2` by simp[] >>
  qpat_x_assum `lcm m 2 = q * 2` kall_tac >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> pure_rewrite_tac[ctm_single_leg] >>
  asm_simp_tac (srw_ss()) [ctg_gap_def,ctm_key_iff,INT_DIVIDES_NEG,GSYM num_divides,LCM_DIVISORS]
QED
