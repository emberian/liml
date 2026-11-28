Theory circleTransportClaimDescent
Ancestors circleTransportWarrant circleTransportPeriods circleTransportObservation
          circleTransportClaim circleTransport integer list
Libs Cooper

Theorem ct_observes_divisibility:
  ct_observes m a b <=> &m int_divides (ct_value a - ct_value b)
Proof
  Cases_on `m = 0`
  >- simp[ct_observes_def,INT_DIVIDES_0,INT_SUB_0,ct_value_injective] >>
  simp[ct_observes_def,ctw_magnitude_divisibility,ct_add_value,ct_neg_value,int_sub]
QED

(* The same argument transports observations of arbitrary result type. *)
Theorem cto_observe_multiple:
  d int_divides (x-y) /\ cto_period P d ==> P x = P y
Proof
  strip_tac >>
  `?k. x-y = k*d` by metis_tac[INT_DIVIDES] >>
  `cto_period P (x-y)` by metis_tac[cto_period_multiple] >>
  `y + (x-y) = x` by Cooper.COOPER_TAC >>
  metis_tac[cto_period_def]
QED

(* Membership in the coset of y is itself observable at period d. This
   gives a separating observer even when d = 0, where each coset is a singleton. *)
Theorem cto_coset_period:
  cto_period (\n. d int_divides (n-y)) d
Proof
  PURE_REWRITE_TAC[cto_period_def] >> BETA_TAC >> qx_gen_tac `n` >>
  `n + d - y = d + (n-y):int` by Cooper.COOPER_TAC >>
  asm_rewrite_tac[] >> irule INT_DIVIDES_LADD >> simp[INT_DIVIDES_REFL]
QED

Theorem ct_observes_universal:
  ct_observes m a b <=>
    !P:int -> bool. cto_period P (&m) ==> (P (ct_value a) <=> P (ct_value b))
Proof
  rewrite_tac[ct_observes_divisibility] >> eq_tac
  >- metis_tac[cto_observe_multiple] >>
  disch_then (qspec_then `\n. &m int_divides (n - ct_value b)` mp_tac) >>
  simp[cto_coset_period,INT_DIVIDES_0]
QED

Theorem ct_loss_separating_observer:
  MEM i (ct_claim_losses old fresh seed path cuts m) <=>
  MEM i cuts /\ ?P:int -> bool.
    cto_period P (&m) /\
    P (ct_value (ct_act old (TAKE i path) seed)) <>
    P (ct_value (ct_act fresh (TAKE i path) seed))
Proof
  simp[ct_claim_losses_member,ct_observes_universal] >> metis_tac[]
QED

(* An observation of any result type can be read from the actual ground key
   precisely when its value survives one modulus shift. The readout is
   constrained only on keys that encode a ticket. *)
Theorem ctw_periodic_factor:
  cto_period P (&m) <=>
    ?read. !ticket. P (ct_value ticket) = read (ctw_observation_key m ticket)
Proof
  eq_tac
  >- (strip_tac >>
      qexists_tac `\k. P (ct_value (@s. ctw_observation_key m s = k))` >>
      qx_gen_tac `t` >> BETA_TAC >>
      qabbrev_tac `s = @u. ctw_observation_key m u = ctw_observation_key m t` >>
      `ctw_observation_key m s = ctw_observation_key m t`
        by (qunabbrev_tac `s` >> SELECT_ELIM_TAC >> metis_tac[]) >>
      metis_tac[cto_observe_multiple,ct_observes_divisibility,ctw_observation_key_iff])
  >> strip_tac >> PURE_REWRITE_TAC[cto_period_def] >> qx_gen_tac `n` >>
  `?a. ct_value a = n + &m` by metis_tac[ct_value_onto] >>
  `?b. ct_value b = n` by metis_tac[ct_value_onto] >>
  `ct_value a - ct_value b = &m` by Cooper.COOPER_TAC >>
  `ctw_observation_key m a = ctw_observation_key m b` by
    metis_tac[ctw_observation_key_iff,ct_observes_divisibility,INT_DIVIDES_REFL] >>
  metis_tac[]
QED

Theorem ctw_ground_periodic_complete:
  (!fs. ctw_ground_claim fs r q m a <=> ctw_ground_claim fs r q m b) <=>
  !P:int -> bool. cto_period P (&m) ==> (P (ct_value a) <=> P (ct_value b))
Proof
  metis_tac[ctw_warrant_indistinguishable,ct_observes_universal]
QED
