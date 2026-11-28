Theory requestTicketAction
Ancestors
  holonomyInterpretation transportHolonomy arithmetic list

(* A ticket packs an arbitrary payload in its high bits and a port-sensitive
   tag in its low bit. Each swap changes charts; idle preserves both fields. *)
Definition rq_flip_ticket_def:
  rq_flip_ticket t = (t DIV 2) * 2 + (1 - t MOD 2)
End

Definition rq_ticket_move_def:
  rq_ticket_move word t = if odd_swaps word then rq_flip_ticket t else t
End

Definition rq_callback_back_def:
  rq_callback_back word k w a rest =
    k (rq_ticket_move word w) (rq_ticket_move word a) rest
End

Theorem rq_flip_payload:
  rq_flip_ticket t DIV 2 = t DIV 2
Proof
  rewrite_tac[rq_flip_ticket_def] >> irule DIV_UNIQUE >>
  qexists_tac `1 - t MOD 2` >> decide_tac
QED

Theorem rq_flip_low_bit:
  rq_flip_ticket t MOD 2 = 1 - t MOD 2
Proof
  rewrite_tac[rq_flip_ticket_def] >> irule MOD_UNIQUE >>
  qexists_tac `t DIV 2` >> decide_tac
QED

Theorem rq_flip_involutive[simp]:
  rq_flip_ticket (rq_flip_ticket t) = t
Proof
  once_rewrite_tac[rq_flip_ticket_def] >>
  rewrite_tac[rq_flip_payload,rq_flip_low_bit] >>
  mp_tac (Q.SPEC `t` (MATCH_MP DIVISION (DECIDE ``0 < 2``))) >> decide_tac
QED

Theorem rq_flip_changes:
  rq_flip_ticket t <> t
Proof
  strip_tac >>
  `t MOD 2 = 1 - t MOD 2` by metis_tac[rq_flip_low_bit] >>
  `t MOD 2 < 2` by simp[] >>
  Cases_on `t MOD 2 = 0` >> fs[] >> decide_tac
QED

Theorem rq_ticket_move_nil[simp]:
  rq_ticket_move [] t = t
Proof simp[rq_ticket_move_def,odd_swaps_def]
QED

Theorem rq_ticket_move_append:
  rq_ticket_move (p ++ q) t = rq_ticket_move q (rq_ticket_move p t)
Proof
  Cases_on `odd_swaps p` >> Cases_on `odd_swaps q` >>
  simp[rq_ticket_move_def,odd_append]
QED

Theorem rq_ticket_move_inverse[simp]:
  rq_ticket_move p (rq_ticket_move p t) = t
Proof
  Cases_on `odd_swaps p` >> simp[rq_ticket_move_def]
QED

Theorem rq_ticket_move_reverse[simp]:
  rq_ticket_move (REVERSE p) t = rq_ticket_move p t
Proof simp[rq_ticket_move_def]
QED

Theorem rq_ticket_move_payload:
  rq_ticket_move p t DIV 2 = t DIV 2
Proof
  rw[rq_ticket_move_def,rq_flip_payload]
QED

Theorem rq_ticket_move_fixed:
  rq_ticket_move p t = t <=> ~odd_swaps p
Proof
  rw[rq_ticket_move_def,rq_flip_changes]
QED

Theorem rq_callback_back_nil[simp]:
  rq_callback_back [] k = k
Proof
  simp[FUN_EQ_THM,rq_callback_back_def]
QED

(* Pull a later continuation environment back through q, then through p. *)
Theorem rq_callback_back_append:
  rq_callback_back (p ++ q) k = rq_callback_back q (rq_callback_back p k)
Proof
  simp[FUN_EQ_THM,rq_callback_back_def,rq_ticket_move_def,odd_append] >>
  Cases_on `odd_swaps p` >> Cases_on `odd_swaps q` >> simp[]
QED

Theorem rq_ticket_move_example:
  rq_ticket_move [T] 100 = 101 /\ rq_ticket_move [T] 101 = 100 /\
  rq_ticket_move [T; F; T] 100 = 100
Proof
  EVAL_TAC
QED
