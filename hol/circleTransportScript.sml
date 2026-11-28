Theory circleTransport
Ancestors integer arithmetic list
Libs Cooper

(* CNeg n stands for -(n+1). There is only one zero. The executable path
   operations use natural arithmetic; HOL integers give their meaning. *)
Datatype:
  ct_int = CPos num | CNeg num
End

Definition ct_value_def:
  ct_value (CPos n) = (&n:int) /\
  ct_value (CNeg n) = -(&(SUC n):int)
End

Definition ct_difference_def:
  ct_difference a b =
    if b <= a then CPos (a-b) else CNeg (b-a-1)
End

Definition ct_add_def:
  ct_add (CPos m) (CPos n) = CPos (m+n) /\
  ct_add (CPos m) (CNeg n) = ct_difference m (SUC n) /\
  ct_add (CNeg m) (CPos n) = ct_difference n (SUC m) /\
  ct_add (CNeg m) (CNeg n) = CNeg (SUC (m+n))
End

Definition ct_neg_def:
  ct_neg (CPos 0) = CPos 0 /\
  ct_neg (CPos (SUC n)) = CNeg n /\
  ct_neg (CNeg n) = CPos (SUC n)
End

Definition ct_degree_def:
  ct_degree [] = CPos 0 /\
  ct_degree (turn::path) = ct_add turn (ct_degree path)
End

Definition ct_reverse_def:
  ct_reverse path = MAP ct_neg (REVERSE path)
End

Definition ct_act_def:
  ct_act grown path ticket = ct_add ticket
    (if grown then ct_neg (ct_degree path) else ct_degree path)
End

Theorem ct_value_injective:
  ct_value a = ct_value b <=> a = b
Proof Cases_on `a` >> Cases_on `b` >> simp[ct_value_def] >> Cooper.COOPER_TAC
QED

Theorem ct_value_onto:
  !i:int. ?a. ct_value a = i
Proof
  gen_tac >> mp_tac (Q.SPEC `i` INT_NUM_CASES) >> strip_tac
  >- (qexists_tac `CPos n` >> simp[ct_value_def])
  >- (Cases_on `n` >> gvs[] >> qexists_tac `CNeg n'` >> simp[ct_value_def])
  >> qexists_tac `CPos 0` >> simp[ct_value_def]
QED

Theorem ct_difference_value:
  ct_value (ct_difference a b) = (&a:int) - &b
Proof rw[ct_difference_def,ct_value_def] >> Cooper.COOPER_TAC
QED

Theorem ct_add_value:
  ct_value (ct_add a b) = ct_value a + ct_value b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[ct_add_def,ct_difference_value,ct_value_def] >>
  Cooper.COOPER_TAC
QED

Theorem ct_neg_value:
  ct_value (ct_neg a) = -ct_value a
Proof
  Cases_on `a` >> Cases_on `n` >> simp[ct_value_def,ct_neg_def] >> Cooper.COOPER_TAC
QED

Theorem ct_degree_value:
  !xs. ct_value (ct_degree xs) = FOLDR ($+) 0 (MAP ct_value xs)
Proof Induct >> simp[ct_degree_def,ct_add_value,ct_value_def]
QED

Theorem ct_add_group:
  ct_add (ct_add a b) c = ct_add a (ct_add b c) /\
  ct_add a b = ct_add b a /\
  ct_add a (CPos 0) = a /\ ct_add (CPos 0) a = a /\
  ct_add a (ct_neg a) = CPos 0 /\ ct_add (ct_neg a) a = CPos 0 /\
  ct_neg (ct_neg a) = a
Proof
  PURE_REWRITE_TAC[GSYM ct_value_injective] >>
  simp[ct_add_value,ct_neg_value,ct_value_def] >> Cooper.COOPER_TAC
QED

Theorem ct_degree_append:
  !p q. ct_degree (p ++ q) = ct_add (ct_degree p) (ct_degree q)
Proof
  Induct >> simp[ct_degree_def] >> rpt gen_tac >>
  metis_tac[ct_add_group]
QED

Theorem ct_degree_reverse:
  !p. ct_degree (ct_reverse p) = ct_neg (ct_degree p)
Proof
  Induct >> simp[ct_reverse_def,ct_degree_def,ct_neg_def,ct_degree_append] >>
  gen_tac >> fs[GSYM ct_reverse_def] >>
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >>
  simp[ct_add_value,ct_neg_value,ct_value_def] >> Cooper.COOPER_TAC
QED

Theorem ct_act_value:
  ct_value (ct_act grown path ticket) =
    ct_value ticket + (if grown then -ct_value (ct_degree path) else ct_value (ct_degree path))
Proof Cases_on `grown` >> simp[ct_act_def,ct_add_value,ct_neg_value]
QED

Theorem ct_act_identity:
  ct_act g [] x = x
Proof
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >> Cases_on `g` >>
  simp[ct_act_value,ct_degree_def,ct_value_def]
QED

Theorem ct_act_append:
  ct_act g (p ++ q) x = ct_act g q (ct_act g p x)
Proof
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >> Cases_on `g` >>
  simp[ct_act_value,ct_degree_append,ct_add_value] >> Cooper.COOPER_TAC
QED

Theorem ct_act_inverse:
  ct_act g (ct_reverse p) (ct_act g p x) = x /\
  ct_act g p (ct_act g (ct_reverse p) x) = x
Proof
  conj_tac >> PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >> Cases_on `g` >>
  simp[ct_act_value,ct_degree_reverse,ct_neg_value] >> Cooper.COOPER_TAC
QED

Theorem ct_act_bijective:
  (!x y. ct_act g p x = ct_act g p y <=> x = y) /\ (!y. ?x. ct_act g p x = y)
Proof metis_tac[ct_act_inverse]
QED

Theorem ct_action_faithful:
  ct_act g p x = ct_act g q x <=> ct_degree p = ct_degree q
Proof
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ct_value_injective)) THENC
            RAND_CONV (REWR_CONV (GSYM ct_value_injective))) >>
  Cases_on `g` >> simp[ct_act_value] >> Cooper.COOPER_TAC
QED

Theorem ct_old_grown_equal:
  ct_act F p x = ct_act T p x <=> ct_degree p = CPos 0
Proof
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ct_value_injective)) THENC
            RAND_CONV (REWR_CONV (GSYM ct_value_injective))) >>
  simp[ct_act_value,ct_value_def] >> Cooper.COOPER_TAC
QED
