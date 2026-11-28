Theory conversionSpinePath
Ancestors
  conversionSpine dependentFrameWarrant requestTicketAction requestTransport
  residentCalculus list option pair arithmetic

(* Recover the conversion edges that actually completed while interpreting an
   arbitrary stream of attempts. A failed edit, a fresh-evidence request, or
   a still outstanding dispatch keeps the current origin and does not append
   a ticket transport. The physical attempt stream remains in the archive. *)
Datatype:
  dsp_hop = <| ds_offset : num; ds_issued : dsp_edge; ds_received : dsp_edge;
    ds_offer : num list; ds_receipt : num list; ds_route : bool list;
    ds_answer : num |>
End

Definition dsp_origin_of_def:
  dsp_origin_of (DSPAt p) = p /\ dsp_origin_of (DSPSent p saved offer) = p
End

Definition dsp_mark_def:
  dsp_mark n (DSPSent p saved offer) (DSPReturn e a) (obs,DSPAt t) =
    (case dsp_row e of NONE => NONE | SOME row =>
       case obs of DSPWire name mode i words =>
         SOME <| ds_offset := n; ds_issued := saved; ds_received := e;
                 ds_offer := offer; ds_receipt := words; ds_route := dsp_marks e row;
                 ds_answer := a |> | _ => NONE) /\
  dsp_mark n c op output = NONE
End

Definition dsp_record_def:
  dsp_record serve vs start cuts n c [] = ([],c) /\
  dsp_record serve vs start cuts n c (op::ops) =
    (let output = dsp_step serve vs start (cuts n) c op;
         (rest,z) = dsp_record serve vs start cuts (SUC n) (SND output) ops
     in ((case dsp_mark n c op output of NONE => rest | SOME h => h::rest),z))
End

Definition dsp_path_def:
  dsp_path (hs:dsp_hop list) = FLAT (MAP (λh. h.ds_route) hs)
End

Definition dsp_arrived_def:
  dsp_arrived p h =
    <| ds_key := h.ds_received.ds_target; ds_clock := p.ds_clock ++ h.ds_route;
       ds_warrant := rq_ticket_move h.ds_route p.ds_warrant; ds_prior := SOME h.ds_answer |>
End

Definition dsp_linked_def:
  (dsp_linked p [] t <=> p = t) /\
  (dsp_linked p (h::hs) t <=>
    dsp_link p h.ds_route h.ds_answer /\ dsp_linked (dsp_arrived p h) hs t)
End

Theorem dsp_mark_origin:
  let output = dsp_step serve vs start fs c op in
  case dsp_mark n c op output of
    NONE => dsp_origin_of (SND output) = dsp_origin_of c
  | SOME h => dsp_origin_of (SND output) = dsp_arrived (dsp_origin_of c) h /\
              dsp_link (dsp_origin_of c) h.ds_route h.ds_answer
Proof
  Cases_on `c` >> Cases_on `op` >>
  simp[dsp_step_def,LET_THM,dsp_origin_of_def,dsp_mark_def,dsp_wire_def] >>
  BasicProvers.every_case_tac >>
  gvs[dsp_origin_of_def,dsp_mark_def,dsp_arrived_def,dsp_arrive_def,dsp_wire_def]
QED

Theorem dsp_record_linked:
  !ops n c hs z. dsp_record serve vs start cuts n c ops = (hs,z) ==>
    dsp_linked (dsp_origin_of c) hs (dsp_origin_of z)
Proof
  Induct >> simp[dsp_record_def,dsp_linked_def] >>
  rpt gen_tac >>
  Cases_on `dsp_step serve vs start (cuts n) c h` >>
  Cases_on `dsp_record serve vs start cuts (SUC n) r ops` >>
  simp[dsp_record_def,LET_THM] >>
  mp_tac (Q.INST [`fs` |-> `cuts n`,`op` |-> `h`] dsp_mark_origin) >>
  simp[LET_THM] >>
  Cases_on `dsp_mark n c h (q,r)` >> simp[dsp_linked_def] >> rw[] >> gvs[dsp_linked_def] >> metis_tac[]
QED

(* Pulling an arriving answer crosses the edge list in the opposite order
   to pushing a warrant. This orientation still matters for a noncommuting
   ticket action, although the present port model acts by one involution. *)
Definition dsp_pull_def:
  dsp_pull [] b = b /\
  dsp_pull (h::hs) b = rq_ticket_move h.ds_route (dsp_pull hs b)
End

Theorem dsp_pull_reverse:
  !hs b. dsp_pull hs b = rq_ticket_move (REVERSE (dsp_path hs)) b
Proof
  Induct >> simp[dsp_pull_def,dsp_path_def,REVERSE_APPEND,rq_ticket_move_append] >>
  simp[rq_ticket_move_def] >> rw[]
QED

Theorem dsp_fused_tickets:
  !hs p t. dsp_linked p hs t ==>
    t.ds_clock = p.ds_clock ++ dsp_path hs /\
    t.ds_warrant = rq_ticket_move (dsp_path hs) p.ds_warrant /\
    (!a. p.ds_prior = SOME a ==>
      ?b. t.ds_prior = SOME b /\ dsp_pull hs b = a)
Proof
  Induct >> simp[dsp_linked_def,dsp_path_def,dsp_pull_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >>
  simp[dsp_arrived_def,dsp_path_def,rq_ticket_move_append,APPEND_ASSOC] >>
  strip_tac >> gvs[dsp_link_def,dsp_pull_def] >> rpt strip_tac >> gvs[]
QED

Theorem dsp_first_pull:
  dsp_linked p (h::hs) t ==>
  ?a. t.ds_prior = SOME a /\ dsp_pull (h::hs) a = rq_ticket_move h.ds_route h.ds_answer
Proof
  simp[dsp_linked_def,dsp_pull_def] >> strip_tac >>
  drule dsp_fused_tickets >> simp[dsp_arrived_def] >> metis_tac[]
QED

Theorem dsp_record_append:
  !xs n c ys.
    dsp_record serve vs start cuts n c (xs ++ ys) =
      (let (hs,mid) = dsp_record serve vs start cuts n c xs;
           (ks,z) = dsp_record serve vs start cuts (n + LENGTH xs) mid ys
       in (hs ++ ks,z))
Proof
  Induct >- (rpt gen_tac >> Cases_on `dsp_record serve vs start cuts n c ys` >> simp[dsp_record_def]) >>
  rpt gen_tac >>
  Cases_on `dsp_step serve vs start (cuts n) c h` >>
  Cases_on `dsp_record serve vs start cuts (SUC n) r xs` >>
  Cases_on `dsp_record serve vs start cuts (SUC (n + LENGTH xs)) r' ys` >>
  simp[dsp_record_def,LET_THM,ADD_CLAUSES] >>
  Cases_on `dsp_mark n c h (q,r)` >> simp[]
QED

(* The mark's index refers to the physical attempt stream, including earlier
   retries. Thus a verifier can locate the exact receiving evidence cut. *)
Theorem dsp_record_indexed:
  !ops n c hs z. dsp_record serve vs start cuts n c ops = (hs,z) ==>
    !h. MEM h hs ==>
    ?pre post before t e a obs row.
      ops = pre ++ DSPReturn e a :: post /\ h.ds_offset = n + LENGTH pre /\
      SND (dsp_record serve vs start cuts n c pre) =
        DSPSent before h.ds_issued h.ds_offer /\
      dsp_step serve vs start (cuts h.ds_offset)
         (DSPSent before h.ds_issued h.ds_offer) (DSPReturn e a) = (obs,DSPAt t) /\
      dsp_row e = SOME row /\
      e = h.ds_received /\ a = h.ds_answer /\ h.ds_route = dsp_marks e row /\
      obs = dsp_wire e h.ds_receipt
Proof
  Induct >> simp[dsp_record_def] >>
  rpt gen_tac >>
  Cases_on `dsp_step serve vs start (cuts n) c h` >>
  Cases_on `dsp_record serve vs start cuts (SUC n) r ops` >>
  simp[dsp_record_def,LET_THM] >>
  Cases_on `dsp_mark n c h (q,r)` >> simp[] >> rw[] >> gvs[]
  >- (first_x_assum drule >> disch_then drule >> strip_tac >>
      qexistsl_tac [`h::pre`,`post`,`before`,`t`,`row`] >> simp[dsp_record_def,ADD_CLAUSES] >>
      Cases_on `dsp_record serve vs start cuts (SUC n) r pre` >> gvs[ADD_CLAUSES])
  >- (qexistsl_tac [`[]`,`ops`] >> Cases_on `c` >> Cases_on `h` >> Cases_on `r` >>
      gvs[dsp_mark_def,dsp_record_def] >> BasicProvers.every_case_tac >> gvs[] >>
      gvs[dsp_returned,dsp_wire_def])
  >> first_x_assum drule >> disch_then drule >> strip_tac >>
     qexistsl_tac [`h::pre`,`post`,`before`,`t`,`row`] >> simp[dsp_record_def,ADD_CLAUSES] >>
     Cases_on `dsp_record serve vs start cuts (SUC n) r pre` >> gvs[ADD_CLAUSES]
QED
