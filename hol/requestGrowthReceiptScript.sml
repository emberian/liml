Theory requestGrowthReceipt
Ancestors
  requestGrowth requestTicketMoveLaws requestTicketMove requestTicketAction
  requestTransport residentCalculus residentChecker list pair alist

(* A receipt can be issued before the rest of the fiber is filled. The first
   word distinguishes an actual reply from a hole, conflict or refusal. *)
Theorem rg_fresh_receipt:
  rg_fresh body_ok ok resume i old fresh donors seams = 1::k::words ==>
  ?row. ALOOKUP donors i = SOME row /\ resume row = 1::k::words
Proof
  rw[rg_fresh_def] >> BasicProvers.every_case_tac >> gvs[]
QED

Theorem rg_selected_receipt:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh donors seams fs vs start pre post l r w a B =
    1::k::words ==>
  ?clock body.
    ALOOKUP (if mode = 1 then old else donors) i = SOME (clock,body) /\
    rq_move fs vs start pre (post ++ clock) l r w a body B = 1::k::words
Proof
  strip_tac >> gvs[rg_run_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[] >>
  imp_res_tac rg_fresh_receipt >> gvs[rg_resume_def] >>
  metis_tac[PAIR]
QED

(* The observable clock and callback come from the same selected row.
   In particular the callback receives the pulled-back reply and origin
   warrant together with the entire actual clock, including its row suffix. *)
Theorem rg_selected_clock:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh donors seams fs vs start pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  ?clock body.
    ALOOKUP (if mode = 1 then old else donors) i = SOME (clock,body) /\
    k = rc_eval (rq_env vs) l /\ src = rq_port start pre /\
    dst = rq_port start (pre ++ (post ++ clock)) /\
    c = rq_clock_code (pre ++ (post ++ clock)) /\
    w0 = w /\ w1 = rq_ticket_move (post ++ clock) w /\
    a0 = rq_ticket_move (post ++ clock) a /\ a1 = a /\
    v = rc_eval (rq_env (a0::w0::c::src::vs)) body
Proof
  disch_then (strip_assume_tac o MATCH_MP rg_selected_receipt) >>
  qexistsl_tac [`clock`,`body`] >> fs[rq_move_success]
QED

Theorem rg_selected_typed_receipt:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh donors seams fs vs start pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
  MEM (src,k,w0) fs /\ MEM (2+src,k,a0) fs /\
  MEM (dst,k,w1) fs /\ MEM (2+dst,k,a1) fs
Proof
  disch_then (strip_assume_tac o MATCH_MP rg_selected_receipt) >>
  metis_tac[rq_move_typed_receipt,rq_move_admits_both_pairs]
QED
