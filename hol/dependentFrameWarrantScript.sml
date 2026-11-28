Theory dependentFrameWarrant
Ancestors
  requestTicketMove requestTicketAction requestTransport requestKeyNormal
  residentConvertedTyping residentCalculus residentChecker list pair

(* The outbound message is fixed before the destination supplies its reply. *)
Definition df_offer_def:
  df_offer vs start pre post l w (row:bool list # rc_term) =
    let path = post ++ FST row in
      [rc_eval (rq_env vs) l; rq_port start pre; rq_port start (pre ++ path);
       rq_clock_code (pre ++ path); w; rq_ticket_move path w]
End

Definition df_warrant_facts_def:
  df_warrant_facts vs start pre post l w (row:bool list # rc_term) =
    let path = post ++ FST row ; k = rc_eval (rq_env vs) l in
      [(rq_port start pre,k,w);
       (rq_port start (pre ++ path),k,rq_ticket_move path w)]
End

Definition df_reply_facts_def:
  df_reply_facts vs start pre post l a (row:bool list # rc_term) =
    let path = post ++ FST row ; k = rc_eval (rq_env vs) l in
      [(2 + rq_port start pre,k,rq_ticket_move path a);
       (2 + rq_port start (pre ++ path),k,a)]
End

Definition df_warrants_def:
  df_warrants fs vs start pre post l w row <=>
    EVERY (\fact. MEM fact fs) (df_warrant_facts vs start pre post l w row)
End

Definition df_replies_def:
  df_replies fs vs start pre post l a row <=>
    EVERY (\fact. MEM fact fs) (df_reply_facts vs start pre post l a row)
End

Definition df_value_def:
  df_value vs start pre post l w a row =
    let path = post ++ FST row ;
        src = rq_port start pre ;
        clock = rq_clock_code (pre ++ path) ;
        pulled = rq_ticket_move path a
    in 1 :: (df_offer vs start pre post l w row ++
          [pulled; a; rc_eval (rq_env (pulled::w::clock::src::vs)) (SND row)])
End

Theorem df_offer_prefix:
  TAKE 7 (df_value vs start pre post l w a row) =
    1 :: df_offer vs start pre post l w row
Proof simp[df_value_def,df_offer_def,LET_THM]
QED

(* Each half of the exchange checks both endpoints in the current facts.
   No assumptions about the origin, destination or callback are implicit. *)
Theorem df_move_equation:
  rq_move fs vs start pre (post ++ FST row) l r w a (SND row) B =
    if cv_decide fs (MAP (K RNat) vs) l RNat /\
       cv_decide fs (MAP (K RNat) vs) r RNat /\
       rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\
       cv_decide fs (rq_context l vs) (SND row) B /\
       df_warrants fs vs start pre post l w row /\
       df_replies fs vs start pre post l a row
    then df_value vs start pre post l w a row else [0]
Proof
  simp[rq_move_normal_eq,rq_supported_def,rc_admits_def,df_value_def,
       df_offer_def,df_warrants_def,df_warrant_facts_def,
       df_replies_def,df_reply_facts_def,LET_THM] >> metis_tac[]
QED

Theorem df_move_ready:
  cv_decide fs (MAP (K RNat) vs) l RNat /\
  cv_decide fs (MAP (K RNat) vs) r RNat /\
  rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\
  cv_decide fs (rq_context l vs) (SND row) B ==>
   ((rq_move fs vs start pre (post ++ FST row) l r w a (SND row) B =
       df_value vs start pre post l w a row) <=>
    df_warrants fs vs start pre post l w row /\
    df_replies fs vs start pre post l a row)
Proof rw[df_move_equation,df_value_def,LET_THM]
QED

Theorem df_revoked_warrant:
  ~df_warrants now vs start pre post l w row ==>
  rq_move now vs start pre (post ++ FST row) l r w a (SND row) B = [0]
Proof simp[df_move_equation]
QED

(* If an offer was dispatched under one cut, the receiver can reuse it
   exactly when the current cut has retained its two warrant facts. *)
Theorem df_warrant_survives:
  df_warrants fs vs start pre post l w row ==>
  (df_warrants now vs start pre post l w row <=>
   !fact. MEM fact (df_warrant_facts vs start pre post l w row) /\ MEM fact fs ==>
          MEM fact now)
Proof simp[df_warrants_def,EVERY_MEM] >> metis_tac[]
QED

Theorem df_fact_roots:
  EVERY (\f. FST f < 2) (df_warrant_facts vs start pre post l w row) /\
  EVERY (\f. 2 <= FST f) (df_reply_facts vs start pre post l a row)
Proof
  simp[df_warrant_facts_def,df_reply_facts_def,LET_THM,rq_port_def,rq_bit_def] >>
  rw[]
QED

(* An arriving reply batch, even one for a different row or a different
   route, cannot restore a revoked warrant by reusing its ticket number. *)
Theorem df_reply_batch_preserves_warrants:
  EVERY (\f. 2 <= FST f) batch ==>
  (df_warrants (batch ++ fs) vs start pre post l w row <=>
   df_warrants fs vs start pre post l w row)
Proof
  mp_tac (CONJUNCT1 df_fact_roots) >>
  simp[df_warrants_def,EVERY_MEM] >> metis_tac[arithmeticTheory.NOT_LESS]
QED

Theorem df_warrant_batch_preserves_replies:
  EVERY (\f. FST f < 2) batch ==>
  (df_replies (batch ++ fs) vs start pre post l a row <=>
   df_replies fs vs start pre post l a row)
Proof
  mp_tac (CONJUNCT2 df_fact_roots) >>
  simp[df_replies_def,EVERY_MEM] >> metis_tac[arithmeticTheory.NOT_LESS]
QED
