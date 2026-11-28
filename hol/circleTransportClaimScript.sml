Theory circleTransportClaim
Ancestors circleTransport integer arithmetic list
Libs Cooper

(* Distance is an executable congruence test even across the signed origin. *)
Definition ct_magnitude_def:
  ct_magnitude (CPos n) = n /\ ct_magnitude (CNeg n) = SUC n
End

Definition ct_observes_def:
  ct_observes m x y <=>
    if m = 0 then x = y
    else ct_magnitude (ct_add x (ct_neg y)) MOD m = 0
End

Definition ct_claim_losses_def:
  ct_claim_losses old fresh seed path cuts modulus =
    FILTER (\i. ~ct_observes modulus (ct_act old (TAKE i path) seed)
                                     (ct_act fresh (TAKE i path) seed)) cuts
End

Theorem ct_signed_self_difference:
  ct_add x (ct_neg x) = CPos 0
Proof
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >>
  simp[ct_add_value,ct_neg_value,ct_value_def]
QED

Theorem ct_observes_refl:
  ct_observes m x x
Proof
  simp[ct_observes_def,ct_signed_self_difference,ct_magnitude_def]
QED

Theorem ct_opposite_difference:
  ct_add (ct_act F p seed) (ct_neg (ct_act T p seed)) =
  ct_add (ct_degree p) (ct_degree p)
Proof
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >>
  simp[ct_add_value,ct_neg_value,ct_act_value] >> Cooper.COOPER_TAC
QED

Theorem ct_doubled_magnitude:
  ct_magnitude (ct_add d d) = 2 * ct_magnitude d
Proof
  Cases_on `d` >> simp[ct_magnitude_def,ct_add_def] >> decide_tac
QED

(* Observation depends only on the prefix winding, independently of seed.
   Modulus zero names exact identity; positive moduli identify congruent tickets. *)
Theorem ct_opposite_ticket_claim:
  ct_observes m (ct_act F p seed) (ct_act T p seed) <=>
  if m = 0 then ct_degree p = CPos 0
  else (2 * ct_magnitude (ct_degree p)) MOD m = 0
Proof
  simp[ct_observes_def,ct_old_grown_equal,ct_opposite_difference,ct_doubled_magnitude]
QED

Theorem ct_claim_losses_member:
  MEM i (ct_claim_losses old fresh seed path cuts m) <=>
  MEM i cuts /\ ~ct_observes m (ct_act old (TAKE i path) seed)
                              (ct_act fresh (TAKE i path) seed)
Proof simp[ct_claim_losses_def,MEM_FILTER] >> metis_tac[]
QED

Theorem ct_claim_losses_same_law:
  !cuts. ct_claim_losses law law seed path cuts m = []
Proof Induct >> simp[ct_claim_losses_def,ct_observes_refl]
QED

Theorem ct_claim_losses_opposite:
  ct_claim_losses F T seed path cuts m =
  FILTER (\i. if m = 0 then ct_degree (TAKE i path) <> CPos 0
             else (2 * ct_magnitude (ct_degree (TAKE i path))) MOD m <> 0) cuts
Proof
  simp[ct_claim_losses_def,ct_opposite_ticket_claim,COND_RAND,COND_RATOR]
QED

Theorem ct_claim_losses_ordered_append:
  ct_claim_losses law1 law2 seed p (a ++ b) m =
  ct_claim_losses law1 law2 seed p a m ++ ct_claim_losses law1 law2 seed p b m
Proof simp[ct_claim_losses_def,FILTER_APPEND_DISTRIB]
QED

Theorem ct_claim_losses_net_zero_excursion:
  ct_claim_losses F T (CPos 7) [CPos 1;CNeg 0] [0;1;2;1] 0 = [1;1] /\
  ct_claim_losses F T (CPos 7) [CPos 1;CNeg 0] [0;1;2;1] 2 = [] /\
  ct_claim_losses F T (CPos 7) [CPos 1;CNeg 0] [0;1;2;1] 3 = [1;1]
Proof simp[ct_claim_losses_opposite] >> EVAL_TAC
QED
