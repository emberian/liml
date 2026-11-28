Theory requestTransportExecution
Ancestors
  vatTranslation vatWire ml_translator requestConversionCanonical requestTransportLaws requestKeyNormal

(* Apply the actual translated closure to an arbitrary encoding of the packet.
   Its return value represents the HOL result, including the original path's
   code even when clock words induce the same permutation of ports. *)
Theorem translated_request_transport:
  AppReturns (LIST_TYPE NUM (21::rq_packet fs vals start prefix suffix lhs rhs warrant reply body B))
    vat_wire_v (LIST_TYPE NUM (rq_run fs vals start prefix suffix lhs rhs warrant reply body B))
Proof
  mp_tac (Q.SPEC `21::rq_packet fs vals start prefix suffix lhs rhs warrant reply body B`
            (BETA_RULE (REWRITE_RULE [Arrow_def] worker_certificate))) >> simp[wire_request_transport]
QED

Theorem translated_request_malformed:
  rq_parse args = NONE ==>
    AppReturns (LIST_TYPE NUM (21::args)) vat_wire_v (LIST_TYPE NUM [2])
Proof
  strip_tac >> mp_tac (Q.SPEC `21::args` (BETA_RULE (REWRITE_RULE [Arrow_def] worker_certificate))) >>
  simp[wire_request_malformed]
QED

(* Invert a success starting with arbitrary input words. The decoded clock,
   tickets, keys and continuation must all belong to the very same request. *)
Theorem wire_request_observation_exact:
  vat_wire (21::ws) = [1;k;p;c;v] <=>
  ?fs vs start pre post l r w a body B.
    ws = rq_packet fs vs start pre post l r w a body B /\
    cv_decide fs (MAP (K RNat) vs) l RNat /\
    cv_decide fs (MAP (K RNat) vs) r RNat /\
    rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\
    k = rc_eval (rq_env vs) r /\ p = rq_port start (pre ++ post) /\
    c = rq_clock_code (pre ++ post) /\
    rq_supported fs (rq_port start pre) k w a /\ rq_supported fs p k w a /\
    cv_decide fs (rq_context r vs) body B /\
    v = rc_eval (rq_env (a::w::c::p::vs)) body
Proof
  simp[vat_wire_def,rq_wire_exact,rq_success] >> metis_tac[rq_formed_nf_complete]
QED
