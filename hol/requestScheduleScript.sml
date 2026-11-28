Theory requestSchedule
Ancestors
  requestTransport requestTransportLaws holonomyInterpretation transportHolonomy
  residentConvertedTyping residentCalculus sorting list

(* A route can carry an exact schedule. Exchange mode instead chooses a
   canonical schedule in each block between admission cuts. *)
Definition rq_schedule_def:
  rq_schedule w = FILTER ($= F) w ++ FILTER ($= T) w
End

Theorem rq_filter_twice[local]:
  !w. FILTER ($= a) (FILTER ($= b) (w:bool list)) =
      if a = b then FILTER ($= b) w else []
Proof
  Induct >> simp[] >> rw[] >> simp[]
QED

Theorem rq_schedule_filter:
  !b w. FILTER ($= b) (rq_schedule w) = FILTER ($= b) w
Proof
  Cases >> simp[rq_schedule_def,FILTER_APPEND_DISTRIB,rq_filter_twice]
QED

Theorem rq_schedule_perm:
  PERM (rq_schedule w) w
Proof simp[PERM_DEF,rq_schedule_filter]
QED

Theorem rq_schedule_complete:
  (!w v. rq_schedule w = rq_schedule v <=> PERM w v)
Proof
  rpt gen_tac >> eq_tac
  >- metis_tac[rq_schedule_perm,PERM_SYM,PERM_TRANS]
  >> simp[rq_schedule_def,PERM_DEF]
QED

Theorem rq_schedule_idempotent[simp]:
  rq_schedule (rq_schedule w) = rq_schedule w
Proof simp[rq_schedule_complete,rq_schedule_perm]
QED

(* A callback on histories descends precisely when it factors through the
   executable representative. This includes any set of callback results. *)
Theorem rq_exchange_observer:
  (!u v. PERM u v ==> viewFn u = viewFn v) <=>
  (!w. viewFn (rq_schedule w) = viewFn w)
Proof metis_tac[rq_schedule_complete,rq_schedule_perm]
QED

Theorem rq_schedule_parity[simp]:
  !w. odd_swaps (rq_schedule w) = odd_swaps w
Proof
  Induct >> simp[rq_schedule_def,odd_swaps_def,odd_append] >>
  Cases_on `h` >> fs[rq_schedule_def,odd_swaps_def,odd_append] >> simp[] >> metis_tac[]
QED

Theorem rq_schedule_port[simp]:
  rq_port start (rq_schedule w) = rq_port start w /\
  rq_port start (rq_schedule pre ++ rq_schedule post) = rq_port start (pre ++ post)
Proof simp[rq_port_def,odd_append]
QED

Theorem rq_schedule_run:
  rq_run fs vs start (rq_schedule pre) (rq_schedule post) l r w a body B =
  [1;k;p;c;v] <=>
  cv_decide fs (MAP (K RNat) vs) l RNat /\ cv_decide fs (MAP (K RNat) vs) r RNat /\
  cv_index_equal l r /\ k = rc_eval (rq_env vs) r /\ p = rq_port start (pre ++ post) /\
  c = rq_clock_code (rq_schedule pre ++ rq_schedule post) /\
  rq_supported fs (rq_port start pre) k w a /\ rq_supported fs p k w a /\
  cv_decide fs (rq_context r vs) body B /\ v = rc_eval (rq_env (a::w::c::p::vs)) body
Proof simp[rq_success]
QED

Theorem rq_schedule_refusal:
  (rq_run fs vs start (rq_schedule pre) (rq_schedule post) l r w a body B = [0]) <=>
  (rq_run fs vs start pre post l r w a body B = [0])
Proof simp[rq_run_def,LET_THM] >> rw[]
QED

Theorem rq_schedule_exact_counterexample:
  rq_schedule [T;F] = rq_schedule [F;T] /\
  rq_clock_code [T;F] <> rq_clock_code [F;T]
Proof EVAL_TAC
QED

(* Archives keep the list of checkpoint blocks. Only the wire projection
   forgets the separators. Concatenation here never reorders a sealed cut. *)
Definition rq_blocks_def:
  rq_blocks blocks = FLAT (MAP rq_schedule blocks)
End

Theorem rq_blocks_append[simp]:
  !xs ys. rq_blocks (xs ++ ys) = rq_blocks xs ++ rq_blocks ys
Proof simp[rq_blocks_def,MAP_APPEND,FLAT_APPEND]
QED

Theorem rq_blocks_exchange:
  !xs ys. LIST_REL PERM xs ys ==> rq_blocks xs = rq_blocks ys
Proof
  rpt strip_tac >> simp[rq_blocks_def] >> AP_TERM_TAC >>
  simp[MAP_EQ_EVERY2,rq_schedule_complete] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac[LIST_REL_LENGTH]
QED

Theorem rq_blocks_transport:
  rq_run fs vs start (rq_blocks pre) (rq_blocks mid) l m w a body1 B1 = [1;k1;p1;c1;v1] /\
  rq_run fs vs start (rq_blocks (pre ++ mid)) (rq_blocks post) m r w a body2 B2 = [1;k2;p2;c2;v2]
  ==>
  rq_run fs vs start (rq_blocks pre) (rq_blocks (mid ++ post)) l r w a body2 B2 = [1;k2;p2;c2;v2]
Proof simp[] >> metis_tac[rq_transport_composes]
QED

Theorem rq_fusing_changes_history:
  rq_clock_code (rq_blocks [[T];[F]]) = 5 /\
  rq_clock_code (rq_blocks [[T;F]]) = 6 /\
  rq_port start (rq_blocks [[T];[F]]) = rq_port start (rq_blocks [[T;F]])
Proof EVAL_TAC
QED
