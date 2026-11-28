Theory requestTicketComposition
Ancestors
  requestTicketAction requestTicketMove requestTicketMoveLaws
  requestTransport requestTransportLaws requestSchedule residentConversion residentCalculus
  holonomyInterpretation transportHolonomy residentConvertedReduction residentConvertedTyping
  residentReduction residentChecker list

(* The saved code sees the cut at which it was authored. Its clock argument
   is filled when the reply arrives, after the whole observed route. *)
Definition rq_open_callback_def:
  rq_open_callback vs src body w a clock =
    rc_eval (rq_env (a::w::clock::src::vs)) body
End

Theorem rq_pulled_callback_returns:
  rq_move fs vs s pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rq_callback_back post (rq_open_callback vs src body) w1 a1 c = v
Proof
  simp[rq_move_success,rq_callback_back_def,rq_open_callback_def] >>
  metis_tac[rq_ticket_move_inverse]
QED

(* A paired reply can travel in reverse even when the admission tables are
   partial. This algebraic statement does not assert that intermediate cuts
   accept either ticket. *)
Theorem rq_contravariant_reply:
  rq_ticket_move (left ++ right) a =
    rq_ticket_move left (rq_ticket_move right a)
Proof
  Cases_on `odd_swaps left` >> Cases_on `odd_swaps right` >>
  simp[rq_ticket_move_def,odd_append]
QED

(* Two local checks agree at the middle cut on BOTH tickets. A single direct
   transport then reproduces the final warrant and original reply, and invokes
   the first continuation under the entire word. Each leg's own result may use
   a different observed clock; neither is substituted for this invocation. *)
Theorem rq_checked_move_composes:
  rq_move fs vs s pre left l m w a1 b0 B0 =
    [1;k;p0;p1;c1;w;w1;a0;a1;v0] /\
  rq_move fs vs s (pre ++ left) right m r w1 a b1 B1 =
    [1;k;p1;p2;c2;w1;w2;a1;a;v1] ==>
  rq_move fs vs s pre (left ++ right) l r w a b0 B0 =
    [1;k;p0;p2;c2;w;w2;a0;a;rq_open_callback vs p0 b0 w a0 c2]
Proof
  simp[rq_move_success,rq_open_callback_def,rq_ticket_move_append,APPEND_ASSOC,
       cv_index_equal_exact] >> rpt strip_tac >> gvs[rq_contravariant_reply] >>
  metis_tac[rq_ticket_move_inverse,rq_ticket_move_append,APPEND_ASSOC]
QED


Theorem rq_ticket_blocks_parity:
  !xs. odd_swaps (rq_blocks xs) = odd_swaps (FLAT xs)
Proof
  Induct >> simp[rq_blocks_def,odd_swaps_def,odd_append,rq_schedule_parity] >>
  fs[rq_blocks_def]
QED

(* Per-checkpoint exchange preserves authorization at the cut in both
   directions, while a successful callback still sees the selected clock. *)
Theorem rq_ticket_blocks_refusal:
  (rq_move fs vs s (rq_blocks pre) (rq_blocks post) l r w a b B = [0]) <=>
  (rq_move fs vs s (FLAT pre) (FLAT post) l r w a b B = [0])
Proof
  simp[rq_move_def,LET_THM,rq_ticket_move_def,rq_port_def,odd_append,
       rq_ticket_blocks_parity] >> rw[]
QED

Theorem rq_context_demands[local]:
  EVERY (cv_supported_type H) (rq_context k vs) <=> rc_supported H k
Proof
  simp[rq_context_def,rc_supported_def,cv_supported_type_def,EVERY_MAP]
QED

Theorem rq_ambient_recheck[local]:
  cv_decide old (MAP (K RNat) vs) k RNat ==>
  (cv_decide fresh (MAP (K RNat) vs) k RNat <=> rc_supported (rc_admits fresh) k)
Proof
  strip_tac >> drule cv_cut_recheck >> disch_then (qspec_then `fresh` mp_tac) >>
  simp[cv_supported_type_def,EVERY_MAP]
QED

(* For a carried successful request, the same observations survive a change
   of admission table exactly when these ground facts still hold. Even a
   receipt embedded in a discarded subterm of a key/annotation counts. *)
Theorem rq_move_cut_recheck:
  rq_move old vs s pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  (rq_move fresh vs s pre post l r w a body B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] <=>
    rq_supported fresh src k w0 a0 /\ rq_supported fresh dst k w1 a1 /\
    rc_supported (rc_admits fresh) l /\ rc_supported (rc_admits fresh) r /\
    cv_supported_type (rc_admits fresh) B /\ rc_supported (rc_admits fresh) body)
Proof
  pure_rewrite_tac[rq_move_success] >> strip_tac >>
  `cv_decide fresh (rq_context l vs) body B <=>
   rc_supported (rc_admits fresh) l /\ cv_supported_type (rc_admits fresh) B /\
   rc_supported (rc_admits fresh) body` by metis_tac[cv_cut_recheck,rq_context_demands] >>
  metis_tac[rq_ambient_recheck]
QED
