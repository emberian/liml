Theory requestTicketMove
Ancestors
  requestTicketAction requestTransport requestKeyNormal residentConvertedTyping list

(* Origin-authorized continuation, waiting with an old warrant. The vat sends
   the pushed warrant, receives an actual destination reply, and calls the
   saved body with that reply pulled back into its original indexed type. *)
Definition rq_move_def:
  rq_move fs vs start pre post l r w a body B =
    let G = MAP (K RNat) vs ;
        src = rq_port start pre ;
        dst = rq_port start (pre ++ post) ;
        k = rc_eval (rq_env vs) l ;
        clock = rq_clock_code (pre ++ post) ;
        neww = rq_ticket_move post w ;
        olda = rq_ticket_move post a ;
        e = rq_env (olda::w::clock::src::vs)
    in
      if cv_decide fs G l RNat /\ cv_decide fs G r RNat /\
         cv_index_equal l r /\ rq_supported fs src k w olda /\
         rq_supported fs dst k neww a /\ cv_decide fs (rq_context l vs) body B
      then [1;k;src;dst;clock;w;neww;olda;a;rc_eval e body]
      else [0]
End

Theorem rq_move_normal_eq:
  rq_move fs vs start pre post l r w a body B =
    let G = MAP (K RNat) vs ;
        src = rq_port start pre ;
        dst = rq_port start (pre ++ post) ;
        k = rc_eval (rq_env vs) l ;
        clock = rq_clock_code (pre ++ post) ;
        neww = rq_ticket_move post w ;
        olda = rq_ticket_move post a ;
        e = rq_env (olda::w::clock::src::vs)
    in
      if cv_decide fs G l RNat /\ cv_decide fs G r RNat /\
         rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\
         rq_supported fs src k w olda /\
         rq_supported fs dst k neww a /\ cv_decide fs (rq_context l vs) body B
      then [1;k;src;dst;clock;w;neww;olda;a;rc_eval e body]
      else [0]
Proof
  Cases_on `cv_decide fs (MAP (K RNat) vs) l RNat` >>
  Cases_on `cv_decide fs (MAP (K RNat) vs) r RNat` >>
  simp[rq_move_def,LET_THM] >> metis_tac[rq_formed_nf_complete]
QED
