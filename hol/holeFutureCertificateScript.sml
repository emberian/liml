Theory holeFutureCertificate
Ancestors
  holeDonation holeObservation holeProtocol replyProtocolObservation replyProtocolCut
  replyProtocol residentConvertedTyping residentChecker residentCalculus requestTransport
  list option pair pred_set combin

(* The recipient grounds a captured lexical environment at its own cut. A
   slot template is a numerical expression in the arity free parameters;
   dependent field admissions come from the protocol which reads it. *)
Definition hfc_locals_def:
  hfc_locals base [] vs = NULL vs /\
  hfc_locals base (A::G) [] = F /\
  hfc_locals base (A::G) (v::vs) =
    (hfc_locals base G vs /\ rc_sem_type (rc_admits base) (rq_env vs) A v)
End

Theorem hfc_locals_exact:
  !G vs. hfc_locals base G vs <=>
    LENGTH vs = LENGTH G /\ rc_sem_env (rc_admits base) G (rq_env vs)
Proof Induct >> Cases_on `vs` >> simp[hfc_locals_def,rq_env_def,FUN_EQ_THM,CONJ_ASSOC]
QED

Definition hfc_enter_def:
  hfc_enter n G vs p slots base <=>
    cv_wfctx (rc_admits base) G /\ hfc_locals base G vs /\ rp_check_code G p /\
    EVERY (λt. rp_checks (K (K (K T))) (REPLICATE n RNat) t RNat) slots
End

Definition hfc_view_def:
  hfc_view G vs p slots w =
    rpo_describe G vs p (MAP (rc_eval (rq_env w)) slots)
End

Theorem hfc_view_compiled:
  hp_pack (hp_run (rq_env w) (hp_compile G (MAP RLit vs) p slots)) = hfc_view G vs p slots w
Proof simp[hp_filling,hfc_view_def,MAP_MAP_o,combinTheory.o_DEF]
QED

Definition hfc_split_def:
  hfc_split n G vs p slots base left right gift ls rs <=>
    let a = hfc_view G vs p slots left; b = hfc_view G vs p slots right in
    LENGTH left = n /\ LENGTH right = n /\ gift = hd_probe base a b /\
    ls = rpo_at (gift ++ base) a /\ rs = rpo_at (gift ++ base) b /\ ls <> rs
End

(* Constructive completeness for a fixed pair: a donation can distinguish
   these completions exactly when the canonical certificate exists. *)
Theorem hfc_pair_complete:
  (?gift ls rs. hfc_split n G vs p slots base left right gift ls rs) <=>
  LENGTH left = n /\ LENGTH right = n /\
  ?other. rpo_at (other ++ base) (hfc_view G vs p slots left) <>
          rpo_at (other ++ base) (hfc_view G vs p slots right)
Proof
  simp[hfc_split_def,LET_THM] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] hd_probe_exact,hd_future_exact]
QED

Definition hfc_screen_def:
  hfc_screen G vs p slots w cut =
    let fields = MAP (rc_eval (rq_env w)) slots in
      rpo_screen (REVERSE fields ++ vs) (rp_inspect G vs p fields cut)
End

Theorem hfc_actual_screen:
  hfc_screen G vs p slots w cut = rpo_at cut (hfc_view G vs p slots w)
Proof simp[hfc_screen_def,LET_THM,hfc_view_def,rpo_adequate]
QED

Theorem hfc_split_receipt:
  hfc_split n G vs p slots base left right gift ls rs ==>
    ls = hfc_screen G vs p slots left (gift ++ base) /\
    rs = hfc_screen G vs p slots right (gift ++ base) /\ ls <> rs /\
    !other. hfc_screen G vs p slots left (other ++ base) <>
            hfc_screen G vs p slots right (other ++ base) ==> set gift SUBSET set other
Proof simp[hfc_split_def,hfc_actual_screen,LET_THM] >> metis_tac[hd_probe_least]
QED

Theorem hfc_locals_grow:
  !G vs. hfc_locals base G vs ==> hfc_locals (gift ++ base) G vs
Proof
  Induct >> Cases_on `vs` >> simp[hfc_locals_def] >> Cases_on `h'` >>
  simp[rc_admits_def] >> metis_tac[]
QED

Theorem hfc_return_grounded:
  hfc_enter n G vs p slots base /\
  rp_inspect G vs p fields (gift ++ base) = RPYield A v ==>
  rc_sem_type (rc_admits (gift ++ base)) (rq_env (REVERSE fields ++ vs)) A v
Proof simp[hfc_enter_def] >> metis_tac[hfc_locals_grow,hfc_locals_exact,rp_yield_typed]
QED
