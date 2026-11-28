Theory circleTransportObservation
Ancestors circleTransport integer arithmetic list
Libs Cooper

Definition cto_delta_def:
  cto_delta g p =
    if g then -ct_value (ct_degree p) else ct_value (ct_degree p)
End

Definition cto_period_def:
  cto_period P (d:int) <=> !x. P (x + d) = P x
End

Definition cto_forward_def:
  cto_forward P (d:int) <=> !x. P x ==> P (x + d)
End

Theorem cto_period_zero[simp]:
  cto_period P 0
Proof simp[cto_period_def]
QED

Theorem cto_cancel_shift[local]:
  !(x:int) d. (x + d) + -d = x /\ (x + -d) + d = x
Proof Cooper.COOPER_TAC
QED

Theorem cto_period_neg:
  cto_period P (-d) <=> cto_period P d
Proof PURE_REWRITE_TAC[cto_period_def] >> metis_tac[cto_cancel_shift]
QED

Theorem cto_period_add:
  cto_period P d /\ cto_period P e ==> cto_period P (d+e)
Proof
  rw[cto_period_def] >> metis_tac[INT_ADD_ASSOC]
QED

Theorem cto_period_sub:
  cto_period P d /\ cto_period P e ==> cto_period P (d-e)
Proof metis_tac[cto_period_neg,cto_period_add,int_sub]
QED

Theorem cto_old_onto:
  !p n. ?t. ct_value (ct_act F p t) = n
Proof metis_tac[ct_value_onto,ct_act_bijective]
QED

Theorem cto_gap_value:
  ct_value (ct_act T p t) =
    ct_value (ct_act F p t) + -(2 * ct_value (ct_degree p))
Proof simp[ct_act_value] >> Cooper.COOPER_TAC
QED

Theorem cto_agree_period:
  (!t. P (ct_value (ct_act F p t)) = P (ct_value (ct_act T p t))) <=>
  cto_period P (-(2 * ct_value (ct_degree p)))
Proof PURE_REWRITE_TAC[cto_period_def,cto_gap_value] >> metis_tac[cto_old_onto]
QED

Theorem cto_preserve_forward:
  (!t. P (ct_value (ct_act F p t)) ==> P (ct_value (ct_act T p t))) <=>
  cto_forward P (-(2 * ct_value (ct_degree p)))
Proof PURE_REWRITE_TAC[cto_forward_def,cto_gap_value] >> metis_tac[cto_old_onto]
QED

Theorem cto_forward_both:
  cto_forward P d /\ cto_forward P (-d) <=> cto_period P d
Proof
  PURE_REWRITE_TAC[cto_period_def,cto_forward_def] >> metis_tac[cto_cancel_shift]
QED

Theorem cto_twice_neg[local]:
  !n:int. -(2 * -n) = 2*n /\ 2 * -n = -(2*n)
Proof Cooper.COOPER_TAC
QED

Theorem cto_reverse_bidirectional:
  (!t. P (ct_value (ct_act F p t)) ==> P (ct_value (ct_act T p t))) /\
  (!t. P (ct_value (ct_act F (ct_reverse p) t)) ==>
       P (ct_value (ct_act T (ct_reverse p) t))) <=>
  (!t. P (ct_value (ct_act F p t)) = P (ct_value (ct_act T p t)))
Proof
  simp[cto_preserve_forward,cto_agree_period,ct_degree_reverse,ct_neg_value,
       GSYM cto_forward_both,cto_twice_neg]
QED

(* Downward closure can hold strictly on the positive generator. *)
Theorem cto_forward_can_be_strict:
  cto_forward (\n. n <= 0) (-2) /\ ~cto_period (\n. n <= 0) (-2)
Proof
  simp[cto_forward_def,cto_period_def] >> Cooper.COOPER_TAC
QED

Theorem cto_all_degrees:
  !n:int. ?p. ct_value (ct_degree p) = n
Proof
  gen_tac >> qspec_then `n` strip_assume_tac ct_value_onto >>
  qexists_tac `[a]` >> simp[ct_degree_def,ct_add_value,ct_value_def]
QED

Theorem cto_all_agree:
  (!p t. P (ct_value (ct_act F p t)) = P (ct_value (ct_act T p t))) <=>
  (!k. cto_period P (2*k))
Proof
  PURE_REWRITE_TAC[cto_agree_period] >> eq_tac >> rw[]
  >- (qspec_then `-k` strip_assume_tac cto_all_degrees >>
      first_x_assum (qspec_then `p` mp_tac) >> simp[cto_twice_neg])
  >> first_x_assum (qspec_then `-ct_value (ct_degree p)` mp_tac) >> simp[cto_twice_neg]
QED

Theorem cto_every_winding_factors:
  (!p t. P (ct_value (ct_act F p t)) = P (ct_value (ct_act T p t))) <=>
  (?h. !x:int. P x = h (x % 2))
Proof
  PURE_REWRITE_TAC[cto_all_agree,cto_period_def] >> eq_tac >> rw[]
  >- (qexists_tac `P` >> gen_tac >>
      first_x_assum (qspecl_then [`x / 2`,`x % 2`] mp_tac) >>
      `x % 2 + 2 * (x / 2) = x` by Cooper.COOPER_TAC >> simp[])
  >> `(x + 2*k) % 2 = x % 2` by Cooper.COOPER_TAC >> metis_tac[]
QED

(* A predicate need not be fixed. Pull its argument back along the comparison
   of the two transport laws, using the original path's signed displacement. *)
Definition cto_reindex_def:
  cto_reindex g h p P (x:int) = P (x + cto_delta g p - cto_delta h p)
End

Theorem cto_action_offset:
  ct_value (ct_act g p t) = ct_value t + cto_delta g p
Proof simp[ct_act_value,cto_delta_def]
QED

Theorem cto_reindex_receipt:
  cto_reindex g h p P (ct_value (ct_act h p t)) = P (ct_value (ct_act g p t))
Proof
  simp[cto_reindex_def,cto_action_offset] >>
  AP_TERM_TAC >> Cooper.COOPER_TAC
QED

Theorem cto_reindex_unique:
  (!t. Q (ct_value (ct_act h p t)) = P (ct_value (ct_act g p t))) <=>
  Q = cto_reindex g h p P
Proof
  eq_tac
  >- (strip_tac >> rw[FUN_EQ_THM] >>
      `?t. ct_value (ct_act h p t) = x` by metis_tac[ct_value_onto,ct_act_bijective] >>
      metis_tac[cto_reindex_receipt])
  >> rw[cto_reindex_receipt]
QED

Theorem cto_reindex_change_twice:
  cto_reindex h j p (cto_reindex g h p P) = cto_reindex g j p P
Proof
  rw[FUN_EQ_THM,cto_reindex_def] >> AP_TERM_TAC >> Cooper.COOPER_TAC
QED

Theorem cto_delta_append:
  cto_delta g (p ++ q) = cto_delta g p + cto_delta g q
Proof
  Cases_on `g` >> simp[cto_delta_def,ct_degree_append,ct_add_value] >> Cooper.COOPER_TAC
QED

Theorem cto_reindex_along_legs:
  cto_reindex g h q (cto_reindex g h p P) = cto_reindex g h (p ++ q) P
Proof
  rw[FUN_EQ_THM,cto_reindex_def,cto_delta_append] >> AP_TERM_TAC >> Cooper.COOPER_TAC
QED

Theorem cto_fixed_reindex:
  cto_reindex F T p P = P <=> cto_period P (-(2 * ct_value (ct_degree p)))
Proof
  metis_tac[cto_reindex_unique,cto_agree_period]
QED
