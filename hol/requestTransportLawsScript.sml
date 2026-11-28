Theory requestTransportLaws
Ancestors
  requestTransport residentConvertedRegularity residentConvertedTyping residentConversion
  residentCalculus residentChecker transportHolonomy portView liveVat arithmetic list combin

Theorem rq_clock_positive:
  !p. 0 < rq_clock_code p
Proof
  Induct >> simp[rq_clock_code_def,rq_bit_def] >> rw[] >> decide_tac
QED

Theorem rq_bit_pair[local]:
  (rq_bit b + 2*x = rq_bit d + 2*y) <=> (b = d) /\ x = y
Proof
  Cases_on `b` >> Cases_on `d` >> simp[rq_bit_def] >> strip_tac >> pop_assum (mp_tac o AP_TERM ``EVEN``) >> simp[EVEN_ADD,EVEN_MULT]
QED

Theorem rq_nonempty_code[local]:
  rq_bit b + 2 * rq_clock_code p <> 1
Proof
  mp_tac (Q.SPEC `p` rq_clock_positive) >> decide_tac
QED

Theorem rq_clock_faithful:
  !p q. rq_clock_code p = rq_clock_code q <=> p = q
Proof
  Induct >> Cases_on `q` >>
  simp[rq_clock_code_def,rq_nonempty_code,rq_bit_pair]
QED

Theorem rq_word_action:
  rq_port start word =
    if port_walk word (if start then Rhs else Lhs) = Rhs then 1 else 0
Proof
  simp[rq_port_def,walk_parity,port_step_def,rq_bit_def] >>
  Cases_on `start` >> Cases_on `odd_swaps word` >> simp[flip_side_def]
QED

Theorem rq_tail[simp]:
  rq_env (x::xs) o SUC = rq_env xs
Proof
  simp[rq_env_def]
QED

Theorem rq_nat_env:
  !vals. rc_sem_env J (MAP (K RNat) vals) (rq_env vals)
Proof
  Induct >> simp[rq_env_def]
QED

Theorem rq_at_two[local]:
  rc_cons w (rc_cons c (rc_cons p e)) 2 = p
Proof
  rewrite_tac[DECIDE ``2 = SUC (SUC 0)``,rc_cons_def]
QED

Theorem rq_telescope_interpretation:
  rc_sem_env (rc_admits fs) (rq_context k vs)
    (rq_env (reply::warrant::code::port::vs)) <=>
  rq_supported fs port (rc_eval (rq_env vs) k) warrant reply
Proof
  simp[rq_context_def,rq_supported_def,rq_env_def,rc_eval_ren,rq_nat_env,
       o_DEF,rq_at_two] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[rq_nat_env]
QED

Theorem rq_nat_context_refl[local]:
  !vs:num list. LIST_REL cv_type_equal (MAP (K RNat) vs) (MAP (K RNat) vs)
Proof
  Induct >> simp[cv_type_equal_def]
QED

(* The converted key occurs at two genuinely different binder depths. *)
Theorem rq_key_reindexes_telescope:
  cv_index_equal l r ==>
  LIST_REL cv_type_equal (rq_context l vs) (rq_context r vs)
Proof
  simp[rq_context_def,cv_type_equal_def,cv_index_equal_exact,rc_eval_ren,
       rq_nat_context_refl]
QED

Theorem rq_continuation_reindex:
  cv_index_equal l r /\
  cv_wfctx J (rq_context l vs) /\ cv_wfctx J (rq_context r vs) ==>
  (cv_has J (rq_context l vs) body B <=> cv_has J (rq_context r vs) body B)
Proof
  metis_tac[rq_key_reindexes_telescope,cv_has_context_conversion]
QED

Theorem rq_success:
  (rq_run fs vs start pre post l r w a body B = [1;k;p;c;v]) <=>
  cv_decide fs (MAP (K RNat) vs) l RNat /\
  cv_decide fs (MAP (K RNat) vs) r RNat /\
  cv_index_equal l r /\
  k = rc_eval (rq_env vs) r /\ p = rq_port start (pre ++ post) /\
  c = rq_clock_code (pre ++ post) /\
  rq_supported fs (rq_port start pre) k w a /\ rq_supported fs p k w a /\
  cv_decide fs (rq_context r vs) body B /\
  v = rc_eval (rq_env (a::w::c::p::vs)) body
Proof
  simp[rq_run_def,LET_THM] >> rw[] >> metis_tac[]
QED

Theorem rq_typed_receipt:
  rq_run fs vs start pre post l r w a body B = [1;k;p;c;v] ==>
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a::w::c::p::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a::w::c::p::vs)) B v /\
  (!env. rc_eval env l = rc_eval env r)
Proof
  simp[rq_success] >> strip_tac >>
  metis_tac[rq_telescope_interpretation,cv_decide_exact,cv_accept_sound,
            cv_index_equal_exact]
QED

Theorem rq_result_admitted:
  rq_run fs vs start pre post l r w a body (RGround root key) =
    [1;k;p;c;v] ==>
  MEM (rc_eval (rq_env (a::w::c::p::vs)) root,
       rc_eval (rq_env (a::w::c::p::vs)) key,v) fs
Proof
  metis_tac[rq_typed_receipt,rc_sem_type_def,rc_admits_def]
QED

(* Earlier stages may have different continuations. Composition reproduces
   the final dependent observation, including every clock symbol. *)
Theorem rq_transport_composes:
  rq_run fs vs start pre mid l m w a body1 B1 = [1;k1;p1;c1;v1] /\
  rq_run fs vs start (pre ++ mid) post m r w a body2 B2 = [1;k2;p2;c2;v2]
  ==>
  rq_run fs vs start pre (mid ++ post) l r w a body2 B2 = [1;k2;p2;c2;v2]
Proof
  simp[rq_success,APPEND_ASSOC,cv_index_equal_exact] >> metis_tac[]
QED

Theorem rq_distinguishes_parallel_words:
  rq_run fs vs s x y l r w a b B = [1;k;p;c;v] /\
  rq_run fs' vs' s' x' y' l' r' w' a' b' B' = [1;k';p';c;v'] ==>
  x ++ y = x' ++ y'
Proof
  metis_tac[rq_success,rq_clock_faithful]
QED

Theorem rq_revoked_at_destination:
  ~rq_supported fs (rq_port start (pre ++ post)) (rc_eval (rq_env vs) r) w a ==>
  rq_run fs vs start pre post l r w a body B = [0]
Proof
  simp[rq_run_def,LET_THM]
QED
