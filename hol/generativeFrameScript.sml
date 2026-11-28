Theory generativeFrame
Ancestors requestTicketAction requestTransport list pair option arithmetic

(* An ordinal names a declaration. Two slots can denote the same numeric
   address while licensing distinct dependent declarations. *)
Datatype:
  gf_slot = GFName num num | GFTicket num num num
End
Datatype:
  gf_result = GFIncoming | GFCaptured num
End
Datatype:
  gf_plan = GFPlan num num num gf_result
End

Definition gf_at_def:
  gf_at ([]:gf_slot list) n = NONE /\
  gf_at (s::ss) 0 = SOME s /\
  gf_at (s::ss) (SUC n) = gf_at ss n
End
Definition gf_scope_def:
  gf_scope [] env = SOME env /\
  gf_scope ((tag,ref,v)::rows) env =
    if tag = 0n then
      if ref = 0 then gf_scope rows (GFName (LENGTH env) v::env) else NONE
    else if tag = 1 then
      case gf_at env ref of SOME (GFName id k) =>
        gf_scope rows (GFTicket id k v::env) | _ => NONE
    else NONE
End
Definition gf_select_def:
  gf_select env k p =
    case gf_at env k of SOME (GFName id addr) =>
      (case gf_at env p of SOME (GFTicket id' addr' t) =>
        if id = id' /\ addr = addr' then SOME (id,addr,t) else NONE
        | _ => NONE)
    | _ => NONE
End

(* In the reply-extended scope slot zero is an independently arriving ticket.
   Destination and callback are compiled at that scope. *)
Definition gf_compile_def:
  gf_compile env k p d c =
    case gf_select env k p of NONE => NONE | SOME (id,addr,w) =>
    case d of 0 => NONE | SUC dest =>
    case c of
      0 => (case gf_at env dest of SOME (GFName id' addr') =>
         if id' = id /\ addr' = addr then SOME (GFPlan addr w addr' GFIncoming) else NONE
         | _ => NONE)
    | SUC cb => case gf_select env dest cb of NONE => NONE | SOME (i,out,t) =>
                    SOME (GFPlan addr w out (GFCaptured t))
End
Definition gf_answer_def:
  gf_answer GFIncoming a = a /\
  gf_answer (GFCaptured t) a = t
End

Theorem gf_select_exact:
  gf_select env k p = SOME (id,addr,t) <=>
    gf_at env k = SOME (GFName id addr) /\ gf_at env p = SOME (GFTicket id addr t)
Proof rw[gf_select_def] >> BasicProvers.every_case_tac >> gvs[]
QED

Theorem gf_compile_sound:
  gf_compile env k p d c = SOME (GFPlan addr w dest action) ==>
  ?id. gf_select env k p = SOME (id,addr,w) /\
       !a. ?di. gf_select (GFTicket id addr a::env) d c =
                    SOME (di,dest,gf_answer action a)
Proof
  Cases_on `d` >> Cases_on `c` >>
  simp[gf_compile_def] >> BasicProvers.every_case_tac >> gvs[gf_at_def,gf_select_exact,gf_answer_def] >> rw[] >> gvs[gf_answer_def]
QED

Theorem gf_compile_complete:
  gf_select env k p = SOME (id,addr,w) /\
  gf_select (GFTicket id addr a::env) d c = SOME (di,dest,t) ==>
  ?action. gf_compile env k p d c = SOME (GFPlan addr w dest action) /\ gf_answer action a = t
Proof
  Cases_on `d` >> Cases_on `c` >>
  simp[gf_select_exact,gf_at_def] >> rw[] >>
  simp[gf_compile_def,gf_select_def,gf_answer_def]
QED

Definition gf_paid_def:
  gf_paid fs home (GFName id addr) = T /\
  gf_paid fs home (GFTicket id addr t) = MEM (home,addr,t) fs
End
Definition gf_stamp_def:
  gf_stamp home path (GFPlan key w dest action) =
    [rq_port home path; rq_clock_code path; key; rq_ticket_move path w]
End
Definition gf_run_def:
  gf_run reply fs env home path (GFPlan key w dest action) =
    let src = rq_bit home ; dst = rq_port home path ; pushed = rq_ticket_move path w in
    if ~EVERY (gf_paid fs src) env \/ ~MEM (dst,key,pushed) fs then [2] else
    case reply of NONE => [1] | SOME a =>
      let back = rq_ticket_move path a; out = gf_answer action back in
      if MEM (dst,key,a) fs /\ MEM (src,key,back) fs /\ MEM (src,dest,out) fs then
        [3;key;dest;a;back;out;rq_clock_code path]
      else [2]
End
Theorem gf_delivery_exact:
  gf_run (SOME a) fs env h path (GFPlan key w dest action) =
    [3;key;dest;a;rq_ticket_move path a;gf_answer action (rq_ticket_move path a);rq_clock_code path]
  <=> EVERY (gf_paid fs (rq_bit h)) env /\
      MEM (rq_port h path,key,rq_ticket_move path w) fs /\
      MEM (rq_port h path,key,a) fs /\ MEM (rq_bit h,key,rq_ticket_move path a) fs /\
      MEM (rq_bit h,dest,gf_answer action (rq_ticket_move path a)) fs
Proof simp[gf_run_def,LET_THM] >> rpt IF_CASES_TAC >> gvs[] >> fs[EVERY_MEM]
QED

Theorem gf_ticket_transport:
  rq_ticket_move path (2 * n + rq_bit b) = 2 * n + rq_port b path
Proof
  Cases_on `b` >> Cases_on `odd_swaps path` >>
  simp[rq_ticket_move_def,rq_flip_ticket_def,rq_port_def,rq_bit_def] >> decide_tac
QED
