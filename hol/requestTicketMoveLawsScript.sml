Theory requestTicketMoveLaws
Ancestors
  requestTicketMove requestTransport requestTransportLaws requestTransportConversion
  residentConvertedTyping
  residentConversion residentCalculus residentChecker arithmetic list combin

Theorem rq_move_success:
  (rq_move fs vs start pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v]) <=>
  cv_decide fs (MAP (K RNat) vs) l RNat /\
  cv_decide fs (MAP (K RNat) vs) r RNat /\ cv_index_equal l r /\
  k = rc_eval (rq_env vs) l /\ src = rq_port start pre /\
  dst = rq_port start (pre ++ post) /\ c = rq_clock_code (pre ++ post) /\
  w0 = w /\ w1 = rq_ticket_move post w /\ a0 = rq_ticket_move post a /\ a1 = a /\
  rq_supported fs src k w0 a0 /\ rq_supported fs dst k w1 a1 /\
  cv_decide fs (rq_context l vs) body B /\
  v = rc_eval (rq_env (a0::w0::c::src::vs)) body
Proof
  simp[rq_move_def,LET_THM] >> rw[] >> metis_tac[]
QED

(* The source closure consumes the reply pulled back from the destination.
   Each side admits the two concrete tickets in its own ground types. *)
Theorem rq_move_typed_receipt:
  rq_move fs vs start pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs))
Proof
  simp[rq_move_success] >> strip_tac >>
  metis_tac[rq_telescope_interpretation,cv_decide_exact,cv_accept_sound,
            cv_index_equal_exact]
QED

Theorem rq_move_result_admitted:
  rq_move fs vs start pre post l r w a body (RGround root key) =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  MEM (rc_eval (rq_env (a0::w0::c::src::vs)) root,
       rc_eval (rq_env (a0::w0::c::src::vs)) key,v) fs
Proof
  metis_tac[rq_move_typed_receipt,rc_sem_type_def,rc_admits_def]
QED

Theorem rq_move_admits_both_pairs:
  rq_move fs vs start pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  MEM (src,k,w0) fs /\ MEM (2+src,k,a0) fs /\
  MEM (dst,k,w1) fs /\ MEM (2+dst,k,a1) fs
Proof
  simp[rq_move_success,rq_supported_def,rc_admits_def] >> metis_tac[]
QED

Theorem rq_move_revoked:
  let k = rc_eval (rq_env vs) l ;
      src = rq_port start pre ;
      dst = rq_port start (pre ++ post)
  in
    (~rq_supported fs src k w (rq_ticket_move post a) \/
     ~rq_supported fs dst k (rq_ticket_move post w) a) ==>
    rq_move fs vs start pre post l r w a body B = [0]
Proof
  rw[LET_THM,rq_move_def]
QED

Theorem rq_move_outcomes:
  rq_move fs vs start pre post l r w a body B = [0] \/
  ?k src dst c w0 w1 a0 a1 v.
    rq_move fs vs start pre post l r w a body B =
      [1;k;src;dst;c;w0;w1;a0;a1;v]
Proof
  rw[rq_move_def,LET_THM] >> metis_tac[]
QED

(* A live destination reply cannot justify relabelling the value seen by the
   old closure at the destination's ground type. This test covers profiles
   which admit the fresh ticket while omitting its old representative there. *)
Theorem rq_move_refuses_stale_reply_retag:
  ~MEM (target,statement,rq_ticket_move post a) fs ==>
  rq_move fs vs start pre post l r w a (RVar 0) (RGround (RLit target) (RLit statement))
    = [0]
Proof
  strip_tac >>
  mp_tac (Q.INST [`body` |-> `RVar 0`,
                  `B` |-> `RGround (RLit target) (RLit statement)`] rq_move_outcomes) >>
  strip_tac >> simp[] >>
  qpat_x_assum `rq_move _ _ _ _ _ _ _ _ _ _ _ = _` (fn th =>
    mp_tac (MATCH_MP rq_move_result_admitted th) >>
    assume_tac (SIMP_RULE (srw_ss()) [rq_move_success,rq_env_def] th)) >>
  gvs[]
QED

(* Independent changes of presentation at either end retain the original
   continuation's judgement, both moved evidence pairs, and the clock word. *)
Theorem rq_move_convert_keys:
  let G = MAP (K RNat) vs in
  cv_decide fs G l RNat /\ cv_decide fs G l' RNat /\
  cv_decide fs G r RNat /\ cv_decide fs G r' RNat /\
  cv_index_equal l l' /\ cv_index_equal r r' ==>
  rq_move fs vs start pre post l r w a body B =
  rq_move fs vs start pre post l' r' w a body B
Proof
  simp[LET_THM] >> strip_tac >>
  `cv_decide fs (rq_context l vs) body B <=> cv_decide fs (rq_context l' vs) body B`
    by metis_tac[rq_callback_decision] >>
  `cv_index_equal l r <=> cv_index_equal l' r'` by
    (fs[cv_index_equal_exact] >> metis_tac[]) >>
  `rc_eval (rq_env vs) l = rc_eval (rq_env vs) l'` by metis_tac[cv_index_equal_exact] >>
  simp[rq_move_def,LET_THM]
QED
