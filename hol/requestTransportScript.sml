Theory requestTransport
Ancestors
  residentConvertedTyping transportHolonomy

Definition rq_bit_def:
  rq_bit b = if b then 1n else 0
End

Definition rq_port_def:
  rq_port start clock = rq_bit (start <> odd_swaps clock)
End

(* The leading 1 distinguishes [] from every nonempty word, including
   an all-idle word. The head occupies the least significant bit. *)
Definition rq_clock_code_def:
  rq_clock_code [] = 1n /\
  rq_clock_code (b::bs) = 2 * rq_clock_code bs + rq_bit b
End

Definition rq_env_def:
  rq_env [] = K 0n /\
  rq_env (v::vs) = rc_cons v (rq_env vs)
End

(* Telescope entries are written in their preceding context. The newest
   variables in the body are reply, warrant, full clock code and live port.
   The two namespaces keep a reply from authorising the same-numbered write. *)
Definition rq_context_def:
  rq_context key vals =
    RGround (RAdd (RLit 2) (RVar 2)) (rc_ren (\i. SUC (SUC (SUC i))) key) ::
    RGround (RVar 1) (rc_ren (\i. SUC (SUC i)) key) ::
    RNat :: RNat :: MAP (K RNat) (vals:num list)
End

Definition rq_supported_def:
  rq_supported fs port key warrant reply <=>
    rc_admits fs port key warrant /\ rc_admits fs (2+port) key reply
End

Definition rq_run_def:
  rq_run fs vals start prefix suffix lhs rhs warrant reply body B =
    let G = MAP (K RNat) vals ;
        old = rq_port start prefix ;
        dest = rq_port start (prefix ++ suffix) ;
        key = rc_eval (rq_env vals) rhs ;
        clock = rq_clock_code (prefix ++ suffix) ;
        e = rq_env (reply::warrant::clock::dest::vals)
    in
      if cv_decide fs G lhs RNat /\ cv_decide fs G rhs RNat /\
         cv_index_equal lhs rhs /\ rq_supported fs old key warrant reply /\
         rq_supported fs dest key warrant reply /\
         cv_decide fs (rq_context rhs vals) body B
      then [1;key;dest;clock;rc_eval e body] else [0]
End
